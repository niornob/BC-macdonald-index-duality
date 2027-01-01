import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Finset.Powerset
import Proof.TorusShift

/-! A recurrence on ordinary power sums. Slot zero of the sequence is
never read. Positive and negative moments are treated separately. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section
variable {F ι : Type*} [Field F]

def signedE (p : ℕ → F) (d : ℕ) : F :=
  if d = 0 then 1 else
    -(∑ j ∈ range d, if _h : j < d then signedE p j * p (d-j) else 0) / (d : F)
termination_by d

def positiveW (p : ℕ → F) (t : F) (d : ℕ) : F :=
  (t^d-1)*signedE p d/(1-t) -
    ∑ j ∈ range d, if _h : 0 < j ∧ j < d then
      signedE p j * positiveW p t (d-j) else 0
termination_by d
decreasing_by omega

variable [CharZero F] [DecidableEq ι]

theorem signedE_eq (s : Finset ι) (a : ι → F) (d : ℕ) :
    signedE (fun j => ∑ i ∈ s, a i^j) d = (lowProd s a).coeff d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => rw [signedE, if_pos rfl, low_zero]
    | succ k =>
      rw [signedE, if_neg (Nat.succ_ne_zero _), div_eq_iff (Nat.cast_ne_zero.mpr
        (Nat.succ_ne_zero k)), mul_comm _ ((k+1 : ℕ) : F), low_newton]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [dif_pos (mem_range.mp hj), ih j (mem_range.mp hj)]

variable [Infinite F]

theorem positiveW_eq (s : Finset ι) (a : ι → F) (t : F)
    (hinj : Set.InjOn a s) (ht : t ≠ 1) (d : ℕ) (hd : 0 < d) :
    positiveW (fun j => ∑ i ∈ s, a i^j) t d =
      ∑ i ∈ s, a i^d * weight s a t i := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [positiveW, signedE_eq, weight_recurrence s a t hinj k,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht.symm), sub_eq_iff_eq_add,
      sum_range_succ', low_zero, one_mul, Nat.sub_zero, sum_range_succ', add_comm _ (∑ i ∈ s, _)]
    simp only [lt_self_iff_false, false_and, dite_false, add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [dif_pos (show 0 < j+1 ∧ j+1 < k+1 by omega), signedE_eq,
      ih _ (by omega) (by omega)]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

noncomputable section

variable {F : Type*} [Field F] [CharZero F] (p : ℕ → F) {t : F}

omit [CharZero F] in
private theorem e_zero : signedE p 0 = 1 := by
  rw [signedE]
  simp

omit [CharZero F] in
private theorem e_one : signedE p 1 = -p 1 := by
  rw [signedE]
  simp [e_zero]

omit [CharZero F] in
theorem positiveW_one (ht : 1 - t ≠ 0) :
    positiveW p t 1 = p 1 := by
  rw [positiveW, e_one]
  simp
  field_simp [ht]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset PowerSeries
noncomputable section

def finitePivot {R : Type*} [CommRing R] (q t : R) (n r k e : ℕ) :=
  (∑ j ∈ range k, t^j) * (1-q^r*t^(2*n+e-k))

theorem sum_tied_leaders {R : Type*} [CommRing R] (q t : R)
    (n r l k e : ℕ) (hk : l+k ≤ n) :
    (∑ j ∈ range k, t^(l+j)*(1-q^r*t^(2*(n-(l+j+1))+1+e))) =
    t^l * finitePivot q t (n-l) r k e := by
  unfold finitePivot
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun j _ => pow_add t l j
  · rw [sum_mul, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [mul_left_comm _ (q^r), ← pow_add, mul_left_comm (t^j) (q^r),
      mul_left_comm (t^l) (q^r), ← pow_add, ← pow_add]
    congr 2
    omega

end
end BCMacdonald.Ward

/-! Initial values for the signed Ward numerator. The index e is
zero on B and one on C. Both signs use the same recurrence. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

def rho (t : F) (e : ℕ) (x : F) :=
  (x^(e+1)-t)/(x^(e+1)-1)

def edgeBias (t : F) (e : ℕ) : F := if e = 0 then 1-t else 0

def testPower (q t : F) (e r : ℕ) (a : F) :=
  (a-q*t^e*a⁻¹) * ∑ j ∈ range r, a^j * (q*a⁻¹)^(r-1-j)

theorem testPower_B (q t a : F) (r : ℕ) :
    testPower q t 0 r a = a^r - (q*a⁻¹)^r := by
  rw [testPower, pow_zero, mul_one]
  exact (Commute.all a (q*a⁻¹)).mul_geom_sum₂ r

theorem rho_inv {x : F} (hx : x ≠ 0) (t : F) (e : ℕ) :
    rho t e x⁻¹ = (t*x^(e+1)-1)/(x^(e+1)-1) := by
  rw [rho, inv_pow, ← mul_div_mul_left _ _ (pow_ne_zero (e+1) hx),
    mul_sub, mul_sub, mul_inv_cancel₀ (pow_ne_zero (e+1) hx), mul_one,
    mul_comm _ t, ← neg_sub, ← neg_sub 1 (x^(e+1)), neg_div, div_neg_eq_neg_div]

theorem rho_start {x : F} (hx : x ≠ 0) (hx2 : x^2 ≠ 1) (t : F)
    {e : ℕ} (he : e = 0 ∨ e = 1) :
    rho t e x + rho t e x⁻¹ = 1+t ∧
    rho t e x*x + rho t e x⁻¹*x⁻¹ = x+x⁻¹ + edgeBias t e ∧
    rho t e x*x⁻¹ + rho t e x⁻¹*x = t*(x+x⁻¹) - edgeBias t e := by
  have hx1 : x ≠ 1 := fun h => hx2 (by rw [h, one_pow])
  rw [rho_inv hx, rho]
  rcases he with rfl | rfl
  · simp only [edgeBias, if_true, zero_add, pow_one]
    refine ⟨?_,?_,?_⟩ <;> field_simp [hx, sub_ne_zero.mpr hx1] <;> ring
  · simp only [edgeBias, Nat.one_ne_zero, if_false, add_zero, sub_zero]
    refine ⟨?_,?_,?_⟩ <;> field_simp [hx, sub_ne_zero.mpr hx2] <;> ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial

variable {R : Type*} [CommRing R]
noncomputable section

def cheb (u v w : R) : ℕ → R[X]
  | 0 => C u
  | 1 => C v * X + C w
  | k+2 => X * cheb u v w (k+1) - cheb u v w k

theorem cheb_degree (u v w : R) (k : ℕ) : (cheb u v w k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => simp [cheb]
      | succ k =>
          cases k with
          | zero => simpa [cheb] using (natDegree_linear_le (a := v) (b := w))
          | succ k =>
              rw [cheb]
              apply (natDegree_sub_le _ _).trans
              apply max_le
              · exact natDegree_mul_le.trans (by
                  have hx := natDegree_X_le (R := R)
                  have hp := ih (k+1) (by omega)
                  omega)
              · exact (ih k (by omega)).trans (by omega)

theorem cheb_top (u v w : R) {k : ℕ} (hk : 0 < k) :
    (cheb u v w k).coeff k = v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases k with
          | zero => simp [cheb]
          | succ k =>
              rw [cheb, coeff_sub, coeff_X_mul]
              have hlow : (cheb u v w k).coeff (k+2) = 0 := by
                exact coeff_eq_zero_of_natDegree_lt (by
                  have hd := cheb_degree u v w k
                  omega)
              rw [hlow, sub_zero]
              exact ih (k+1) (by omega) (by omega)

end
end BCMacdonald.Ward

/-! Pair the two signs on a single monomial a^i (a⁻¹)^j. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

def pairMon (t : F) (e i j : ℕ) : F[X] :=
  if j ≤ i then cheb (1+t) 1 (edgeBias t e) (i-j)
  else cheb (1+t) t (-edgeBias t e) (j-i)

theorem cheb_eval {x y A B u v w : F} (h : x*y = 1) (h₀ : A+B = u)
    (h₁ : A*x+B*y = v*(x+y)+w) (d : ℕ) :
    (cheb u v w d).eval (x+y) = A*x^d+B*y^d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [cheb, h₀]
    | 1 => simp [cheb, h₁]
    | k+2 =>
      rw [cheb, eval_sub, eval_mul, eval_X, ih (k+1) (by omega), ih k (by omega)]
      linear_combination (A*x^k+B*y^k)*h

theorem pairMon_eval {x : F} (hx : x ≠ 0) (hx2 : x^2 ≠ 1) (t : F)
    {e : ℕ} (he : e = 0 ∨ e = 1) (i j : ℕ) :
    (pairMon t e i j).eval (x+x⁻¹) =
      rho t e x*(x^i*(x⁻¹)^j) + rho t e x⁻¹*((x⁻¹)^i*x^j) := by
  obtain ⟨h₀,h₁,h₂⟩ := rho_start hx hx2 t he
  unfold pairMon
  split
  next h =>
    have h₃ : rho t e x*x + rho t e x⁻¹*x⁻¹ = 1*(x+x⁻¹)+edgeBias t e := by
      rw [one_mul,h₁]
    rw [cheb_eval (mul_inv_cancel₀ hx) h₀ h₃]
    rw [show i = i-j+j by omega]
    simp only [Nat.add_sub_cancel, pow_add]
    have h₄ : x^j*(x⁻¹)^j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination -(rho t e x*x^(i-j) + rho t e x⁻¹*(x⁻¹)^(i-j))*h₄
  next h =>
    have h₃ : rho t e x*x⁻¹ + rho t e x⁻¹*x = t*(x⁻¹+x) + -edgeBias t e := by
      rw [add_comm x⁻¹ x, ← sub_eq_add_neg, h₂]
    rw [add_comm x x⁻¹, cheb_eval (inv_mul_cancel₀ hx) h₀ h₃]
    rw [show j = j-i+i by omega]
    simp only [Nat.add_sub_cancel, pow_add]
    have h₄ : x^i*(x⁻¹)^i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination -(rho t e x*(x⁻¹)^(j-i) + rho t e x⁻¹*x^(j-i))*h₄

theorem pairMon_degree (t : F) (e i j : ℕ) :
    (pairMon t e i j).natDegree ≤ i+j := by
  unfold pairMon
  split <;> exact (cheb_degree _ _ _ _).trans (by omega)

theorem pairMon_top (t : F) (e i j : ℕ) :
    (pairMon t e i j).coeff (i+j) =
    (if j = 0 then 1 else 0) + (if i = 0 then t else 0) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [pairMon, cheb]
    simp only [pairMon, if_neg (show ¬ j ≤ 0 by omega), Nat.sub_zero, zero_add,
      if_neg hj, if_true, cheb_top _ _ _ (show 0 < j by omega)]
  by_cases hj : j = 0
  · subst j
    simp only [pairMon, Nat.zero_le, if_true, Nat.sub_zero, add_zero, if_neg hi,
      cheb_top _ _ _ (show 0 < i by omega)]
  rw [if_neg hj, if_neg hi, add_zero]
  unfold pairMon
  split <;> exact coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (cheb_degree _ _ _ _) (by omega))

end
end BCMacdonald.Ward

/-! Add h factors of a+t²/a before pairing the signs. At top degree
only terms choosing the same direction in every factor contribute. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

def pairShift (t : F) (e i j : ℕ) : ℕ → F[X]
  | 0 => pairMon t e i j
  | h+1 => pairShift t e (i+1) j h + C (t^2) * pairShift t e i (j+1) h

def wordValue (a t : F) (i j h : ℕ) :=
  a^i * (a⁻¹)^j * (a+t^2*a⁻¹)^h

theorem pairShift_eval {x : F} (hx : x ≠ 0) (hx2 : x^2 ≠ 1) (t : F)
    {e : ℕ} (he : e = 0 ∨ e = 1) (i j h : ℕ) :
    (pairShift t e i j h).eval (x+x⁻¹) =
      rho t e x * wordValue x t i j h + rho t e x⁻¹ * wordValue x⁻¹ t i j h := by
  induction h generalizing i j with
  | zero => simp only [pairShift, pairMon_eval hx hx2 t he, wordValue, pow_zero, mul_one, inv_inv]
  | succ h ih =>
    rw [pairShift, eval_add, eval_mul, eval_C, ih, ih]
    unfold wordValue
    simp only [pow_succ]
    ring

theorem pairShift_coeff (t : F) (e i j h d : ℕ) (hd : i+j+h ≤ d) :
    (pairShift t e i j h).coeff d =
      if d = i+j+h then
        (if j = 0 then 1 else 0) + (if i = 0 then (t^2)^h*t else 0)
      else 0 := by
  induction h generalizing i j with
  | zero =>
    simp only [pairShift, add_zero, pow_zero, one_mul]
    split
    next he => rw [he, pairMon_top]
    next he =>
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (pairMon_degree t e i j) (by omega))
  | succ h ih =>
    rw [pairShift, coeff_add, coeff_C_mul, ih (i+1) j (by omega), ih i (j+1) (by omega)]
    rw [show i+1+j+h = i+j+(h+1) by omega, show i+(j+1)+h = i+j+(h+1) by omega]
    simp only [Nat.succ_ne_zero, if_false, zero_add, add_zero]
    split_ifs <;> ring

end
end BCMacdonald.Ward

/-! The paired polynomial A of equation (4), for every test power.
The summand has total length r+h. Its top degree can come only
from the two extreme terms of the geometric sum. -/
namespace BCMacdonald.Ward
open Polynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def signPoly (q t : F) (e r h : ℕ) : F[X] :=
  ∑ j ∈ range r, C (q^(r-1-j)) *
    (pairShift t e (j+1) (r-1-j) h - C (q*t^e) * pairShift t e j (r-j) h)

private theorem test_expand (q t a : F) (e r h : ℕ) :
    testPower q t e r a * (a+t^2*a⁻¹)^h =
    ∑ j ∈ range r, q^(r-1-j) * (wordValue a t (j+1) (r-1-j) h -
      q*t^e * wordValue a t j (r-j) h) := by
  rw [testPower, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  unfold wordValue
  rw [show r-j=r-1-j+1 by omega, pow_succ a j, pow_succ (a⁻¹) (r-1-j), mul_pow]
  ring

theorem signPoly_eval {x : F} (hx : x ≠ 0) (hx2 : x^2 ≠ 1) (q t : F)
    {e : ℕ} (he : e = 0 ∨ e = 1) (r h : ℕ) :
    (signPoly q t e r h).eval (x+x⁻¹) =
      rho t e x * (testPower q t e r x * (x+t^2*x⁻¹)^h) +
      rho t e x⁻¹ * (testPower q t e r x⁻¹ * (x⁻¹+t^2*(x⁻¹)⁻¹)^h) := by
  rw [signPoly, eval_finset_sum, test_expand, test_expand, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_sub, eval_mul, eval_C,
    pairShift_eval hx hx2 t he, pairShift_eval hx hx2 t he]
  ring

theorem signPoly_degree (q t : F) (e r h : ℕ) :
    (signPoly q t e r h).natDegree ≤ r+h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  rw [signPoly, finset_sum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hlt := mem_range.mp hj
  rw [coeff_C_mul, coeff_sub, coeff_C_mul, pairShift_coeff _ _ _ _ _ _ (by omega),
    pairShift_coeff _ _ _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
  ring

theorem signPoly_top (q t : F) (e r h : ℕ) (hr : 0 < r) :
    (signPoly q t e r h).coeff (r+h) = 1 - q^r*t^(2*h+1+e) := by
  rw [signPoly, finset_sum_coeff]
  have hs : (∑ j ∈ range r, (C (q^(r-1-j)) *
      (pairShift t e (j+1) (r-1-j) h - C (q*t^e) * pairShift t e j (r-j) h)).coeff (r+h)) =
      ∑ j ∈ range r, ((if j = r-1 then (1:F) else 0) -
        (if j = 0 then q^r*t^(2*h+1+e) else 0)) := by
    refine sum_congr rfl fun j hj => ?_
    have hlt := mem_range.mp hj
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, pairShift_coeff _ _ _ _ _ _ (by omega),
      if_pos (show r+h=j+1+(r-1-j)+h by omega), pairShift_coeff _ _ _ _ _ _ (by omega),
      if_pos (show r+h=j+(r-j)+h by omega)]
    rw [if_neg (show j+1 ≠ 0 by omega), if_neg (show r-j ≠ 0 by omega), add_zero, zero_add]
    rw [mul_sub]
    congr 1
    · by_cases hj' : j = r-1
      · subst j
        simp
      · rw [if_neg hj', if_neg (by omega), mul_zero]
    · by_cases hj' : j = 0
      · subst j
        rw [if_pos rfl, if_pos rfl, Nat.sub_zero, pow_add t (2*h+1), pow_succ t (2*h), pow_mul t 2,
          show q^r = q^(r-1)*q by rw [← pow_succ, Nat.sub_add_cancel hr]]
        ring
      · rw [if_neg hj', if_neg hj', mul_zero, mul_zero]
  rw [hs, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr hr)]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

open Finset

variable {ι R : Type*} [CommRing R]

def elemOn (s : Finset ι) (y : ι → R) (k : ℕ) :=
  ∑ u ∈ s.powersetCard k, ∏ j ∈ u, y j

theorem prod_elemOn (s : Finset ι) (y : ι → R) (a t : R) :
    (∏ j ∈ s, (a - t*y j)) =
      ∑ d ∈ range (s.card+1), (-t)^d * elemOn s y d * a^(s.card-d) := by
  classical
  rw [Finset.prod_sub, Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion]
  unfold elemOn
  apply Finset.sum_congr rfl
  intro d hd
  conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hcard := (Finset.mem_powersetCard.mp hu).2
  have hsub := (Finset.mem_powersetCard.mp hu).1
  rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
  have hdiff : (s \ u).card = s.card - d := by rw [Finset.card_sdiff_of_subset hsub, hcard]
  rw [hdiff, hcard]
  ring

end BCMacdonald.Ward

namespace BCMacdonald.Ward

theorem other_fraction {F : Type*} [Field F] (a x t : F)
    (ha : a ≠ 0) (hx : x ≠ 0) :
    ((a-t*x)/(a-x))*((a-t*x⁻¹)/(a-x⁻¹)) =
      (a+t^2*a⁻¹-t*(x+x⁻¹))/(a+a⁻¹-(x+x⁻¹)) := by
  field_simp [ha, hx]
  ring

end BCMacdonald.Ward

/-! A rank parameter and power sums determine every weighted Laurent
moment. T = t^n, where n is the number of reciprocal pairs. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section
variable {κ F : Type*} [Fintype κ] [Field F]

def spectrum (p : ℕ → F) (t T : F) : ℤ → F
  | .ofNat 0 => (1-T^2)/(1-t)
  | .ofNat (k+1) => positiveW p t (k+1)
  | .negSucc k => T^2/t * positiveW p t⁻¹ (k+1)

structure PairData (a : κ × Bool → F) (t : F) : Prop where
  pos : 0 < Fintype.card κ
  inj : Function.Injective a
  pair : ∀ i, a (i,true) * a (i,false) = 1
  t0 : t ≠ 0
  t1 : t ≠ 1
  edge : ∀ i, a i^2 ≠ t

variable [DecidableEq κ] [CharZero F] {a : κ × Bool → F} {t : F}

theorem spectrum_eq (L : PairData a t) (k : ℤ) :
    spectrum (fun j => ∑ i, a i ^ j) t (t ^ Fintype.card κ) k =
      ∑ i, a i ^ k * weight univ a t i := by
  cases k with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    cases k with
    | zero =>
      simp only [spectrum,pow_zero,one_mul]
      have h := moment_zero univ a t L.inj.injOn fun i _ => pair_ne_zero a L.pair i
      rw [card_univ, Fintype.card_prod, Fintype.card_bool, pow_mul] at h
      rw [div_eq_iff (sub_ne_zero.mpr L.t1.symm), mul_comm _ (1-t)]
      exact h.symm
    | succ k =>
      exact positiveW_eq univ a t L.inj.injOn L.t1 _ (Nat.succ_pos k)
  | negSucc k =>
    have hi : Function.Injective (fun i => (a i)⁻¹) := fun _ _ he => L.inj (inv_inj.mp he)
    have h := positiveW_eq univ (fun i => (a i)⁻¹) t⁻¹ hi.injOn
      (mt inv_eq_one.mp L.t1) (k+1) (Nat.succ_pos k)
    have hs : (fun j : ℕ => ∑ i, ((a i)⁻¹)^j) = (fun j : ℕ => ∑ i, (a i)^j) :=
      funext fun j => sum_inv_pair a L.pair (fun x => x^j)
    have hp : (t^Fintype.card κ)^2/t = t^(2*Fintype.card κ-1) := by
      have hn := L.pos
      rw [div_eq_iff L.t0, ← pow_succ, ← pow_mul,
        show 2*Fintype.card κ-1+1 = Fintype.card κ*2 by omega]
    rw [hs] at h
    simp only [spectrum, zpow_negSucc, ← inv_pow]
    rw [hp, h, reflect_weight a t L.pair L.t0 (fun x => x^(k+1))]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial Finset
noncomputable section

variable {ι κ F : Type*} [Field F] [DecidableEq ι]

variable [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem prod_flip (a : κ × Bool → F) (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (i : κ × Bool) : a i * a (i.1,!i.2) = 1 := by
  rcases i with ⟨i,b⟩
  cases b
  · exact (mul_comm _ _).trans (hp i)
  · exact hp i

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {κ F : Type*} [Field F]

def pairY (a : κ × Bool → F) (i : κ) :=
  a (i,true) + a (i,false)

def pivotNumer (s : Finset κ) (y : κ → F) (z q t : F) (e r : ℕ) :=
  ∑ d ∈ range (s.card+1), (-t)^d * elemOn s y d *
    (signPoly q t e r (s.card-d)).eval z

def signedTerm (s : Finset κ) (y : κ → F) (x q t : F) (e r : ℕ) :=
  rho t e x * testPower q t e r x * ∏ j ∈ s, (x+t^2*x⁻¹-t*y j)

theorem pivotNumer_eq (s : Finset κ) (y : κ → F) {x : F} (hx : x ≠ 0)
    (hx2 : x^2 ≠ 1) (q t : F) {e : ℕ} (he : e = 0 ∨ e = 1) (r : ℕ) :
    pivotNumer s y (x+x⁻¹) q t e r =
      signedTerm s y x q t e r + signedTerm s y x⁻¹ q t e r := by
  rw [pivotNumer, signedTerm, signedTerm, prod_elemOn, prod_elemOn,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [signPoly_eval hx hx2 q t he]
  ring

variable [Fintype κ] [DecidableEq κ]

def pairDen (y : κ → F) (i : κ) := ∏ j ∈ univ.erase i, (y i-y j)

def finiteRow (y : κ → F) (q t : F) (e r : ℕ) (f : κ → F) :=
  ∑ i, f i * pivotNumer (univ.erase i) y (y i) q t e r / pairDen y i

variable {a : κ × Bool → F} {t : F}

omit [DecidableEq κ] in
theorem PairData.ne_sq (L : PairData a t) (i : κ × Bool) : a i ^ 2 ≠ 1 := by
  intro he
  rw [pow_two] at he
  have hh := prod_flip a L.pair i
  have h := L.inj (mul_left_cancel₀ (pair_ne_zero a L.pair i) (he.trans hh.symm))
  have h' := congrArg Prod.snd h
  simp at h'

omit [DecidableEq κ] in
theorem PairData.flip (L : PairData a t) (i : κ) :
    a (i,false) = (a (i,true))⁻¹ :=
  eq_inv_of_mul_eq_one_right (L.pair i)

omit [DecidableEq κ] in
theorem PairData.y (L : PairData a t) (i : κ × Bool) : pairY a i.1 = a i+(a i)⁻¹ := by
  rw [← eq_inv_of_mul_eq_one_right (prod_flip a L.pair i)]
  rcases i with ⟨i,b⟩
  cases b <;> simp [pairY, add_comm]

omit [DecidableEq κ] in
theorem PairData.y_inj (L : PairData a t) : Function.Injective (pairY a) := by
  intro i j h
  have he : (a (i,true) - a (j,true))*(a (i,true) - a (j,false)) = 0 := by
    unfold pairY at h
    linear_combination a (i,true)*h - L.pair i + L.pair j
  rcases mul_eq_zero.mp he with hi | hi <;>
    exact congrArg Prod.fst (L.inj (sub_eq_zero.mp hi))

theorem pairEdges_eq (L : PairData a t) (i : κ × Bool) :
    pairEdges a t i = (∏ j ∈ univ.erase i.1, (a i+t^2*(a i)⁻¹-t*pairY a j)) /
      pairDen (pairY a) i.1 := by
  rw [pairEdges, pairDen, ← prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, L.y i, pairY, L.flip j]
  exact other_fraction _ _ _ (pair_ne_zero a L.pair i) (pair_ne_zero a L.pair (j,true))

end
end BCMacdonald.Ward

/-! Identification of the finite-rank paired rows with the two
rational shift tests, before multiplying by the integral weight. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]
  {a : κ × Bool → F} {t : F}

theorem finiteRow_eq (L : PairData a t) (q : F) {e : ℕ} (he : e = 0 ∨ e = 1)
    (r : ℕ) (f : κ → F) :
    finiteRow (pairY a) q t e r f =
    ∑ i : κ × Bool, (rho t e (a i)*testPower q t e r (a i)) * f i.1 * pairEdges a t i := by
  rw [finiteRow, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have h := pivotNumer_eq (univ.erase i) (pairY a) (pair_ne_zero a L.pair (i,true))
    (L.ne_sq (i,true)) q t he r
  have h' : pairY a i = a (i,true)+(a (i,true))⁻¹ := L.y (i,true)
  rw [← h', ← L.flip i] at h
  rw [h, Fintype.sum_bool, pairEdges_eq L, pairEdges_eq L]
  unfold signedTerm
  simp only [div_eq_mul_inv]
  ring

theorem finiteRow_B (L : PairData a t) (q : F) (r : ℕ) (f : κ → F) :
    finiteRow (pairY a) q t 0 r f = testB a q t r (fun i => f i.1) := by
  rw [finiteRow_eq L q (Or.inl rfl), testB]
  refine sum_congr rfl fun i _ => ?_
  rw [short_edges a t L.pair i (L.ne_sq i) (L.edge i), testPower_B, rho, zero_add, pow_one]
  ring

theorem finiteRow_C (L : PairData a t) (q : F) (r : ℕ) (f : κ → F) :
    finiteRow (pairY a) q t 1 r f = testC a q t r (fun i => f i.1) := by
  rw [finiteRow_eq L q (Or.inr rfl), testC]
  refine sum_congr rfl fun i _ => ?_
  rw [weight_edges a t L.pair i, testPower, pow_one, rho, show 1+1=2 from rfl]
  ring

end
end BCMacdonald.Ward

/-! Extend the short-root correction to every signed integer exponent. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section
variable {κ F : Type*} [Fintype κ] [Field F]

def up (S : ℤ → F) (t T : F) : ℕ → F
  | 0 => 0
  | 1 => 1-T
  | k+2 => t * up S t T k + (1-t) * S (k+1)

def down (S : ℤ → F) (t T : F) : ℕ → F
  | 0 => 0
  | 1 => (1-T - (1-t)*S 0) / t
  | k+2 => (down S t T k - (1-t)*S (-(k+1))) / t

def shortSpectrum (p : ℕ → F) (t T : F) (z : ℤ) :=
  let S := spectrum p t T
  S z + match z with
  | .ofNat k => up S t T k
  | .negSucc k => down S t T (k+1)

variable [DecidableEq κ] {a : κ × Bool → F} {t : F}

def deltaWeight (a : κ × Bool → F) (t : F) (z : ℤ) : F :=
    (∑ i, a i^z * shortWeight a t i) - (∑ i, a i^z * weight univ a t i)

theorem delta_zero (L : PairData a t) : deltaWeight a t 0 = 0 := by
  simp only [deltaWeight, zpow_zero, one_mul, short_zero a t L.inj L.pair L.edge, sub_self]

theorem delta_one (L : PairData a t) : deltaWeight a t 1 = 1-t^Fintype.card κ := by
  simp only [deltaWeight, zpow_one]
  exact short_one a t L.inj L.pair L.edge

theorem delta_step (L : PairData a t) (z : ℤ) :
    deltaWeight a t (z+2) = t * deltaWeight a t z +
      (1-t) * ∑ i, a i^(z+1) * weight univ a t i := by
  apply short_step a t L.edge (fun i => a i^z) (fun i => a i^(z+1)) (fun i => a i^(z+2))
  · intro i
    rw [zpow_add_one₀ (pair_ne_zero a L.pair i), mul_comm]
  · intro i
    rw [show z+2=z+1+1 by omega, zpow_add_one₀ (pair_ne_zero a L.pair i) (z+1), mul_comm]

variable [CharZero F]

theorem up_eq (L : PairData a t) (k : ℕ) :
    up (spectrum (fun j => ∑ i, a i ^ j) t (t ^ Fintype.card κ)) t
      (t^Fintype.card κ) k = deltaWeight a t k := by
  induction k using Nat.twoStepInduction with
  | zero => exact (delta_zero L).symm
  | one => exact (delta_one L).symm
  | more k ih _ =>
    rw [up, ih, spectrum_eq L, Nat.cast_add, Nat.cast_ofNat, delta_step L]

theorem down_eq (L : PairData a t) (k : ℕ) :
    down (spectrum (fun j => ∑ i, a i ^ j) t (t ^ Fintype.card κ)) t
      (t^Fintype.card κ) k = deltaWeight a t (-(k : ℤ)) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, neg_zero, delta_zero L, down]
  | one =>
    have h := delta_step L (-1)
    rw [show (-1:ℤ)+2=1 by decide, neg_add_cancel, delta_one L] at h
    rw [down, spectrum_eq L, div_eq_iff L.t0, Nat.cast_one]
    linear_combination h
  | more k ih _ =>
    have h := delta_step L (-((k+2:ℕ) : ℤ))
    rw [show -((k+2:ℕ) : ℤ)+2 = -(k:ℤ) by omega,
      show -((k+2:ℕ) : ℤ)+1 = -((k:ℤ)+1) by omega] at h
    rw [down, ih, spectrum_eq L, div_eq_iff L.t0]
    linear_combination h

theorem shortSpectrum_eq (L : PairData a t) (z : ℤ) :
    shortSpectrum (fun j => ∑ i, a i ^ j) t (t ^ Fintype.card κ) z =
      ∑ i, a i^z * shortWeight a t i := by
  unfold shortSpectrum
  cases z with
  | ofNat k =>
    dsimp only
    rw [up_eq L, spectrum_eq L, deltaWeight, Int.ofNat_eq_natCast, add_sub_cancel]
  | negSucc k =>
    dsimp only
    rw [down_eq L, spectrum_eq L, deltaWeight,
      show -((k+1 : ℕ) : ℤ) = Int.negSucc k by omega, add_sub_cancel]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

open SD3 SD3.Graded Kernel.Formal
noncomputable section
variable {n : ℕ}

def otherPower (i : Fin n × Bool) (k : ℕ) : Poly n :=
  (∑ j, (letterPoly j : Poly n)^k) - (letterPoly i)^k -
    (letterPoly (i.1, !i.2))^k

private def pairPower (j : Fin n) (k : ℕ) : Poly n :=
  (letterPoly (j, true) : Poly n)^k + (letterPoly (j, false) : Poly n)^k

private theorem allPower_eq_pairs (k : ℕ) :
    (∑ j, (letterPoly j : Poly n)^k) = ∑ j : Fin n, pairPower j k := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rfl

private theorem otherPower_eq_erase (i : Fin n × Bool) (k : ℕ) :
    otherPower i k = ∑ j ∈ Finset.univ.erase i.1, pairPower j k := by
  have hp : (letterPoly i : Poly n)^k +
      (letterPoly (i.1, !i.2) : Poly n)^k = pairPower i.1 k := by
    rcases i with ⟨j, s⟩
    cases s <;> simp [pairPower, add_comm]
  have hs : (∑ j, (letterPoly j : Poly n)^k) =
      (∑ j ∈ Finset.univ.erase i.1, pairPower j k) + pairPower i.1 k := by
    rw [allPower_eq_pairs, ← Finset.sum_erase_add _ _ (Finset.mem_univ i.1)]
  rw [otherPower, hs, ← hp]
  abel

private theorem twist_pairPower_other (i : Fin n × Bool) (j : Fin n)
    (hji : j ≠ i.1) (k : ℕ) : twist (dir i) (pairPower j k) = pairPower j k := by
  rw [pairPower, map_add, map_pow, map_pow,
    BCMacdonald.Ward.twist_letter_other i j hji true,
    BCMacdonald.Ward.twist_letter_other i j hji false]
  simp [add_comm]

theorem twist_otherPower (i : Fin n × Bool) (k : ℕ) :
    twist (dir i) (otherPower i k) = otherPower i k := by
  rw [otherPower_eq_erase, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact twist_pairPower_other i j (Finset.mem_erase.mp hj).1 k

theorem embed_otherPower (i : Fin n × Bool) (k : ℕ) :
    embed (otherPower i k) =
      (∑ j, (coords n j)^k) - (coords n i)^k - ((coords n i)⁻¹)^k := by
  have ho : coords n (i.1, !i.2) = (coords n i)⁻¹ := by
    change (torus n).signed i.1 (!i.2) = _
    exact opp_inverse i
  rw [otherPower, map_sub, map_sub, map_sum]
  simp_rw [map_pow, embed_letter]
  rw [ho]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3.Graded Kernel Kernel.Formal Alphabet PowerSeries
noncomputable section

def ps {F : Type*} [Field F] {ι : Type*} [Fintype ι] (a : ι → F) (j : ℕ) :=
  ∑ i, (a i)^j

theorem torus_ps (n j : ℕ) :
    sums (torus n).torus j = ps (coords n) (j+1) := by
  rw [(torus n).torus_sums, ps, Fintype.sum_prod_type]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3.Graded Kernel.Formal
noncomputable section

theorem coords_data (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    PairData (coords n) (Q n ^ m) := by
  have L := coords_letters n m hn hm
  exact ⟨L.pos,L.inj,L.pair,L.t0,L.t1,fun i => coords_sq_ne i m hm⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset SD3.Graded Kernel.Formal
noncomputable section

def elemProduct {κ R : Type*} [CommRing R] (s : Finset κ) (y : κ → R) (ks : List ℕ) :=
  (ks.map (elemOn s y)).prod

def elemRow {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]
    (y : κ → F) (q t : F) (e r : ℕ) (ks : List ℕ) :=
  finiteRow y q t e r (fun i => elemProduct (univ.erase i) y ks)

variable {n m : ℕ}

end
end BCMacdonald.Ward
