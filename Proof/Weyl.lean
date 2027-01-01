import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Proof.LaurentProducts

/-! The two Weyl alternants are the same determinant with different
boundary exponents. The columns correspond to torus coordinates. -/
namespace BCMacdonald.Weyl
open SD3 Kernel
noncomputable section
variable {n : ℕ} {R : Type*} [Field R]

def rev (χ : Character n R) : Character n R where
  val w := χ.val (-w)
  unit := by simp [χ.unit]
  add a b := by rw [neg_add, χ.add]

theorem rev_signed (χ : Character n R) (i : Fin n) (s : Bool) :
    (rev χ).signed i s = χ.signed i (!s) := by
  have h : -signedUnit i s = signedUnit i (!s) := by
    funext j
    cases s <;> by_cases he : j = i <;> simp [signedUnit, he]
  exact congrArg χ.val h

def coord (χ : Character n R) (i : Fin n) := χ.signed i true + χ.signed i false

theorem rev_coord (χ : Character n R) : coord (rev χ) = coord χ := by
  funext i
  simp [coord, rev_signed, add_comm]

def alt (χ : Character n R) (c : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k i => χ.signed i false ^ k.val - χ.signed i true ^ (k.val + c)

end
end BCMacdonald.Weyl

namespace BCMacdonald.Weyl

open Polynomial

noncomputable section

variable {R : Type*} [Field R]

def basis (a : R) : ℕ → Polynomial R
  | 0 => 1
  | 1 => X + C a
  | k + 2 => X * basis a (k + 1) - basis a k

theorem basis_spec (a : R) (k : ℕ) :
    (basis a k).Monic ∧ (basis a k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basis]
  | one => exact ⟨monic_X_add_C a, natDegree_X_add_C a⟩
  | more k ih ih1 =>
      have hmain := ih1.1
      have hdeg : (basis a k).natDegree < (X * basis a (k + 1)).natDegree := by
        rw [natDegree_X_mul hmain.ne_zero, ih.2, ih1.2]
        omega
      constructor
      · change (X * basis a (k + 1) - basis a k).Monic
        exact (monic_X.mul hmain).sub_of_left (degree_lt_degree hdeg)
      · change (X * basis a (k + 1) - basis a k).natDegree = k + 2
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg,
          natDegree_X_mul hmain.ne_zero, ih1.2]

theorem basis_det {n : ℕ} (a : R) (v : Fin n → R) :
    (Matrix.of fun i j : Fin n => (basis a j.val).eval (v i)).det =
      (Matrix.vandermonde v).det := by
  symm
  apply Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
  · intro j
    exact (basis_spec a j.val).2
  · intro j
    exact (basis_spec a j.val).1

end
end BCMacdonald.Weyl

namespace BCMacdonald.Weyl

open Finset
noncomputable section

theorem pair_det {R : Type*} [Field R] {n : ℕ} (x : Fin n → R) :
    (∏ ij : SD3.PairIndex n, (x ij.val.2 - x ij.val.1)^2) =
      (Matrix.vandermonde x).det ^ 2 := by
  classical
  have hpair : (∏ ij : SD3.PairIndex n, (x ij.val.2 - x ij.val.1)) =
      ∏ ij : Fin n × Fin n, if ij.1 < ij.2 then x ij.2 - x ij.1 else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (p := fun ij : Fin n × Fin n => ij.1 < ij.2)
      _ (fun ij => by simp) (fun ij => x ij.2 - x ij.1)).symm
  have hdouble : (∏ ij : Fin n × Fin n, if ij.1 < ij.2 then x ij.2 - x ij.1 else 1) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    have e (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
      ext j
      simp [Finset.mem_Ioi]
    rw [Fintype.prod_prod_type]
    simp [e, Finset.prod_filter]
  have hdet : (∏ ij : SD3.PairIndex n, (x ij.val.2 - x ij.val.1)) =
      (Matrix.vandermonde x).det := by
    rw [hpair, hdouble, Matrix.det_vandermonde]
  calc
    ∏ ij : SD3.PairIndex n, (x ij.val.2 - x ij.val.1)^2 =
        (∏ ij : SD3.PairIndex n, (x ij.val.2 - x ij.val.1))^2 := by
          simpa using (Finset.prod_pow (Finset.univ : Finset (SD3.PairIndex n)) 2
            (fun ij => x ij.val.2 - x ij.val.1))
    _ = _ := by rw [hdet]

theorem pair_four {R : Type*} [Field R] (x u y v : R)
    (hx : x*u = 1) (hy : y*v = 1) :
    (1-x*y)*(1-x*v)*((1-u*y)*(1-u*v)) = ((y+v)-(x+u))^2 := by
  let d : R := (x + u) - (y + v)
  have hleft : (1-x*y)*(1-x*v) = x*d := by
    dsimp [d]
    linear_combination -hx + x^2 * hy
  have hright : (1-u*y)*(1-u*v) = u*d := by
    dsimp [d]
    linear_combination -hx + u^2 * hy
  rw [hleft, hright]
  dsimp [d]
  rw [show x * (x + u - (y + v)) * (u * (x + u - (y + v))) =
      (x*u) * (x + u - (y + v))^2 by ring, hx]
  ring

end
end BCMacdonald.Weyl

/-! Transform both alternants to Vandermonde determinants using monic
polynomials in z+z⁻¹. Their product recovers the root weight at t=q. -/
namespace BCMacdonald.Weyl
open SD3 Kernel
noncomputable section
variable {n c : ℕ} {R : Type*} [Field R]

theorem basis_row (hc : c = 1 ∨ c = 2) (x u : R) (hx : x*u = 1) (k : ℕ) :
    (1-x^c) * (basis (if c = 1 then (1 : R) else 0) k).eval (x+u) =
      u^k - x^(k+c) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basis]
  | one =>
    rcases hc with rfl | rfl
    · simp [basis]
      linear_combination -hx
    · simp [basis]
      linear_combination -x * hx
  | more k h₀ h₁ =>
    rw [basis, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, mul_sub,
      mul_left_comm _ (x+u), h₁, h₀]
    rw [show k+1+c = k+c+1 by omega, show k+2+c = k+c+2 by omega,
      pow_succ x (k+c), pow_succ u k, pow_add u k 2, pow_add x (k+c) 2]
    linear_combination (u^k - x^(k+c)) * hx

theorem alt_det (hc : c = 1 ∨ c = 2) (χ : Character n R) :
    (alt χ c).det =
      (∏ i, (1 - χ.signed i true ^ c)) * (Matrix.vandermonde (coord χ)).det := by
  let a := if c = 1 then (1 : R) else 0
  rw [← basis_det a, ← Matrix.det_mul_column, ← Matrix.det_transpose (alt χ c)]
  congr 1
  ext i k
  exact (basis_row hc _ _ (χ.inverse_pair i) k.val).symm

theorem single_factor (χ : Character n R) (i : Fin n) (s : Bool) (c : ℕ) :
    χ.val (SD3.root c (.inl (i,s))) = χ.signed i s ^ c := by
  rw [Character.signed, ← χ.val_nsmul]
  congr 1

theorem pair_factor (χ : Character n R) (c : ℤ) (ij : PairIndex n) :
    (∏ st : Bool × Bool, (1 - χ.val (SD3.root c (.inr (ij,st))))) =
      (coord χ ij.val.2 - coord χ ij.val.1)^2 := by
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, SD3.root, χ.add]
  exact pair_four _ _ _ _ (χ.inverse_pair _) (χ.inverse_pair _)

theorem weight_det (hc : c = 1 ∨ c = 2) (χ : Character n R) :
    (∏ l : Label n, (1 - χ.val (SD3.root c l))) =
      (alt χ c).det * (alt (rev χ) c).det := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp_rw [pair_factor, Fintype.prod_bool, single_factor]
  rw [pair_det, Finset.prod_mul_distrib, alt_det hc, alt_det hc, rev_coord]
  simp only [rev_signed, Bool.not_true, pow_two]
  ac_rfl

end
end BCMacdonald.Weyl

namespace BCMacdonald.Weyl

abbrev Index (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

def exponent {n : ℕ} (c : ℕ) (p : Index n) : SD3.Weight n :=
  fun i => if p.2 i then (↑(p.1 i).val : ℤ) + c else -(↑(p.1 i).val : ℤ)

theorem exponent_injective {n c : ℕ} (hc : 0 < c) :
    Function.Injective (exponent (n := n) c) := by
  intro p q hp
  have hcZ : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
  have hcoord (i : Fin n) : exponent c p i = exponent c q i := congrFun hp i
  have hsign (i : Fin n) : p.2 i = q.2 i := by
    have he := hcoord i
    cases h₁ : p.2 i <;> cases h₂ : q.2 i <;>
      simp [exponent, h₁, h₂] at he ⊢ <;> omega
  have hperm (i : Fin n) : p.1 i = q.1 i := by
    have he := hcoord i
    apply Fin.ext
    cases h : q.2 i <;> simp [exponent, hsign i, h] at he <;> omega
  apply Prod.ext
  · exact Equiv.ext hperm
  · exact funext hsign

theorem card_index (n : ℕ) : Fintype.card (Index n) = 2^n * Nat.factorial n := by
  simp [Index, Fintype.card_perm, mul_comm]

end BCMacdonald.Weyl

/-! Each alternant has one term for each signed permutation. -/
namespace BCMacdonald.Weyl
open SD3 Kernel
noncomputable section
variable {n : ℕ} {R : Type*} [Field R]

def parity (s : Bool) : ℤˣ := if s then -1 else 1

def sign (p : Index n) : ℤˣ :=
  Equiv.Perm.sign p.1 * ∏ i, parity (p.2 i)

def localWeight (i : Fin n) (k c : ℕ) (s : Bool) : Weight n :=
  (if s then k+c else k) • signedUnit i s

theorem exponent_eq (p : Index n) (c : ℕ) :
    exponent c p = ∑ i, localWeight i (p.1 i).val c (p.2 i) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · cases h : p.2 j <;> simp [exponent, h, localWeight, signedUnit]
  · intro i _ hi
    simp [localWeight, signedUnit, Ne.symm hi]
  · simp

theorem alt_entry (χ : Character n R) (c : ℕ) (k i : Fin n) :
    alt χ c k i = ∑ s : Bool, (↑(parity s) : ℤ) * χ.val (localWeight i k.val c s) := by
  rw [Fintype.sum_bool]
  simp only [localWeight, χ.val_nsmul]
  simp [alt, parity, Character.signed, sub_eq_add_neg, add_comm]

theorem alt_sum (χ : Character n R) (c : ℕ) :
    (alt χ c).det = ∑ p : Index n, (↑(sign p) : ℤ) * χ.val (exponent c p) := by
  rw [Matrix.det_apply', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [alt_entry, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [exponent_eq, χ.val_sum, Finset.prod_mul_distrib]
  simp [sign, Units.coe_prod, mul_assoc]

end
end BCMacdonald.Weyl

namespace BCMacdonald.Weyl
open SD3.Graded Kernel Kernel.Formal
noncomputable section
variable {n c : ℕ}

theorem embed_monomial (w : SD3.Weight n) (a : ℤ) :
    embed (atom (0,0,w) a) = (a : K n) * (torus n).val w := by
  have ha : (a : K n) = embed (atom (0 : Power n) a) := by
    rw [← map_intCast embed a, AddMonoidAlgebra.intCast_def, Int.cast_id]
    rfl
  rw [ha, torus, ← map_mul, atom_mul, zero_add, mul_one]

theorem embed_base (n : ℕ) (d : ℤ) :
    embed (slice n d 1 0) = ∏ l : SD3.Label n, (1 - (torus n).val (SD3.root d l)) := by
  rw [← coeff_integrand, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Character.integrand, map_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro l _
  rw [Fintype.prod_unique]
  simp [slot, geom, Character.site]

def term (c : ℕ) (p r : Index n) : Poly n :=
  atom (0,0,exponent c p + -exponent c r) ((sign p : ℤ) * (sign r : ℤ))

theorem base_expansion (n : ℕ) (hc : c = 1 ∨ c = 2) :
    slice n c 1 0 = ∑ p : Index n, ∑ r : Index n, term c p r := by
  apply injective
  rw [embed_base, weight_det hc, alt_sum, alt_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [term, embed_monomial, Int.cast_mul, (torus n).add, rev]
  dsimp only
  ac_rfl

theorem read_term (hc : 0 < c) (p r : Index n) :
    readCT 0 0 (term c p r) = if p = r then 1 else 0 := by
  rw [term, readCT_atom]
  simp only [Prod.mk.injEq, true_and, ← sub_eq_add_neg, sub_eq_zero,
    (exponent_injective hc).eq_iff]
  split
  · subst r
    exact Int.units_coe_mul_self _
  · rfl

theorem base_value (n : ℕ) (hc : c = 1 ∨ c = 2) :
    level n c 1 0 0 = (2 : ℤ)^n * Nat.factorial n := by
  rw [level, ← read_slice, base_expansion n hc, map_sum]
  have hpos : 0 < c := by omega
  simp [map_sum, read_term hpos, -Fintype.card_prod, card_index]

theorem base_equal_nonzero (n : ℕ) :
    level n 1 1 0 0 = level n 2 1 0 0 ∧ level n 1 1 0 0 ≠ 0 := by
  have hb : level n 1 1 0 0 = (2 : ℤ)^n * Nat.factorial n :=
    base_value n (c := 1) (.inl rfl)
  have hc : level n 2 1 0 0 = (2 : ℤ)^n * Nat.factorial n :=
    base_value n (c := 2) (.inr rfl)
  rw [hb, hc]
  exact ⟨rfl, mul_ne_zero (pow_ne_zero _ (by decide)) (Int.ofNat_ne_zero.mpr
    (Nat.factorial_ne_zero _))⟩

theorem duality_iff_letterAverages (n : ℕ) :
    SD3.Duality n ↔ LetterAverages n := by
  obtain ⟨he, hne⟩ := base_equal_nonzero n
  exact (letterAverages_iff_duality n he hne).symm

end
end BCMacdonald.Weyl
