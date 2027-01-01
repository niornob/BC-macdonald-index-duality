import Mathlib.Algebra.Polynomial.Eval.Coeff
import Proof.ScalarFields

/-! Recover power sums of y=x+1/x from the positive power sums
of a reciprocal alphabet. Index k in the input denotes power k+1. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {κ F : Type*} [Field F]

def pairPowers (s : Finset κ) (a : κ × Bool → F) (k : ℕ) :=
  ∑ i ∈ s, (a (i,true)^(k+1) + a (i,false)^(k+1))

def ySumPoly (F : Type*) [Field F] (b d : ℕ) : MvPolynomial ℕ F :=
  if d = 0 then C (b : F) else
    X (d-1) - ∑ j ∈ (range d).attach,
      C ((cheb (2:F) 1 0 d).coeff j.val) * ySumPoly F b j.val
termination_by d
decreasing_by exact mem_range.mp j.property

theorem pair_power_expand {x y : F} (h : x*y = 1) (k : ℕ) :
    x^(k+1)+y^(k+1) =
      (∑ j ∈ range (k+1), (cheb (2:F) 1 0 (k+1)).coeff j * (x+y)^j) + (x+y)^(k+1) := by
  have he := cheb_eval (A := (1:F)) (B := 1) (u := 2) (v := 1) (w := 0)
    h (by ring) (by ring) (k+1)
  simp only [one_mul] at he
  rw [← he, ← Polynomial.eval₂_id,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (cheb_degree _ _ _ _)),
    sum_range_succ, cheb_top _ _ _ (Nat.succ_pos k)]
  simp

theorem eval_ySumPoly (s : Finset κ) (a : κ × Bool → F)
    (ha : ∀ i, a (i,true)*a (i,false) = 1) (d : ℕ) :
    eval (pairPowers s a) (ySumPoly F s.card d) = ∑ i ∈ s, (pairY a i)^d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [ySumPoly]
    cases d with
    | zero => simp
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), map_sub, eval_X, Nat.succ_sub_one,
        sum_attach (range (k+1)) (fun j => C ((cheb (2:F) 1 0 (k+1)).coeff j) *
          ySumPoly F s.card j)]
      rw [map_sum, pairPowers]
      simp_rw [fun i => pair_power_expand (ha i) k, sum_add_distrib]
      rw [sum_comm]
      have hsum : (∑ j ∈ range (k+1), eval (pairPowers s a)
          (C ((cheb (2:F) 1 0 (k+1)).coeff j) * ySumPoly F s.card j)) =
          ∑ j ∈ range (k+1), ∑ i ∈ s, (cheb (2:F) 1 0 (k+1)).coeff j * (pairY a i)^j := by
        refine sum_congr rfl fun j hj => ?_
        rw [map_mul, eval_C, ih j (mem_range.mp hj), mul_sum]
      rw [hsum]
      unfold pairY
      exact add_sub_cancel_left _ _

end
end BCMacdonald.Ward

/-! Newton's identity on a finite subalphabet without any ordering choices. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {κ R : Type*} [CommRing R]

theorem eval_esymm_subtype (s : Finset κ) (y : κ → R) (k : ℕ) :
    eval (fun i : s => y i) (esymm s R k) = elemOn s y k := by
  classical
  let e : s ↪ κ := Function.Embedding.subtype _
  have he : (univ : Finset s).map e = s := by
    ext i
    simp [e]
  simp only [esymm, map_sum, map_prod, eval_X, elemOn]
  conv_rhs => rw [← he, powersetCard_map, sum_map]
  refine sum_congr rfl fun v _ => ?_
  change (∏ i ∈ v, y (i:κ)) = ∏ j ∈ v.map e, y j
  rw [prod_map]
  rfl

theorem eval_psum_subtype (s : Finset κ) (y : κ → R) (k : ℕ) :
    eval (fun i : s => y i) (psum s R k) = ∑ i ∈ s, y i ^ k := by
  simp only [psum, map_sum, map_pow, eval_X]
  exact sum_attach s (fun i => y i ^ k)

theorem elemOn_newton (s : Finset κ) (y : κ → R) (k : ℕ) :
    (k:R) * elemOn s y k = (-1)^(k+1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1)^a.1 * elemOn s y a.1 * (∑ i ∈ s, y i ^ a.2) := by
  have h := congrArg (eval (fun i : s => y i)) (mul_esymm_eq_sum s R k)
  simp only [map_mul, map_sum, map_natCast, map_pow, map_neg, map_one, eval_psum_subtype,
    eval_esymm_subtype] at h
  exact h

end
end BCMacdonald.Ward

/-! A single polynomial in the power sums of the remaining pairs works
for every choice of distinguished coordinate and sign. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

def pairElemPoly (F : Type*) [Field F] (b k : ℕ) : MvPolynomial ℕ F :=
  if k = 0 then 1 else
    C ((k : F)⁻¹) * ((-1)^(k+1) * (∑ a ∈ antidiagonal k,
      if h : a.1 < k then (-1)^a.1 * pairElemPoly F b a.1 * ySumPoly F b a.2 else 0))
termination_by k

def pairProductPoly (F : Type*) [Field F] (b : ℕ) (ks : List ℕ) : MvPolynomial ℕ F :=
  (ks.map (pairElemPoly F b)).prod

variable {κ F : Type*} [Field F] [CharZero F]

theorem eval_pairElemPoly (s : Finset κ) (a : κ × Bool → F)
    (ha : ∀ i, a (i,true)*a (i,false) = 1) (k : ℕ) :
    eval (pairPowers s a) (pairElemPoly F s.card k) = elemOn s (pairY a) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [pairElemPoly]
    by_cases hk : k = 0
    · simp [hk,elemOn]
    rw [if_neg hk, map_mul, eval_C, ← div_eq_inv_mul, div_eq_iff (Nat.cast_ne_zero.mpr hk),
      mul_comm _ (k:F), elemOn_newton]
    simp only [map_mul, map_pow, map_neg, map_one, map_sum]
    rw [sum_filter]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v.1 < k
    · rw [dif_pos hv, if_pos hv, map_mul, map_mul, map_pow, map_neg, map_one, ih _ hv,
        eval_ySumPoly s a ha]
    · rw [dif_neg hv, if_neg hv, map_zero]

theorem eval_pairProductPoly (s : Finset κ) (a : κ × Bool → F)
    (ha : ∀ i, a (i,true)*a (i,false) = 1) (ks : List ℕ) :
    eval (pairPowers s a) (pairProductPoly F s.card ks) = elemProduct s (pairY a) ks := by
  induction ks with
  | nil => simp [pairProductPoly, elemProduct]
  | cons k ks ih =>
    change eval (pairPowers s a) (pairElemPoly F s.card k * pairProductPoly F s.card ks) = _
    rw [map_mul, eval_pairElemPoly s a ha, ih]
    rfl

end
end BCMacdonald.Ward

/-! The selected tests use the same polynomial f for every deleted
pair, exactly as required in (3) of the moments note. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {κ F : Type*} [Field F] [Fintype κ] [DecidableEq κ]

def deletePair (p : ℕ → F) (x : F) (k : ℕ) :=
  p k - x^(k+1) - (x⁻¹)^(k+1)

theorem pairPowers_erase (a : κ × Bool → F) (ha : ∀ i, a (i,true)*a (i,false) = 1)
    (i : κ × Bool) :
    deletePair (pairPowers univ a) (a i) = pairPowers (univ.erase i.1) a := by
  funext k
  rw [deletePair, ← eq_inv_of_mul_eq_one_right (prod_flip a ha i)]
  unfold pairPowers
  rw [← add_sum_erase _ _ (mem_univ i.1)]
  rcases i with ⟨i,b⟩
  cases b <;> simp only [Bool.not_true, Bool.not_false] <;> ring

def deletedTest (a : κ × Bool → F) (f : MvPolynomial ℕ F) (i : κ × Bool) : F :=
  eval (deletePair (pairPowers univ a) (a i)) f

variable [CharZero F] {a : κ × Bool → F} {t : F}

theorem deletedTest_pairProduct (ha : ∀ i, a (i,true)*a (i,false) = 1) (ks : List ℕ) :
    deletedTest a (pairProductPoly F (Fintype.card κ-1) ks) =
      fun i : κ × Bool => elemProduct (univ.erase i.1) (pairY a) ks := by
  funext i
  rw [deletedTest, pairPowers_erase a ha i]
  simpa only [card_erase_of_mem (mem_univ i.1), card_univ] using
    eval_pairProductPoly (univ.erase i.1) a ha ks

theorem elemRow_testB (L : PairData a t) (q : F) (r : ℕ) (ks : List ℕ) :
    elemRow (pairY a) q t 0 r ks =
      testB a q t r (deletedTest a (pairProductPoly F (Fintype.card κ-1) ks)) := by
  rw [elemRow, finiteRow_B L, deletedTest_pairProduct L.pair]

theorem elemRow_testC (L : PairData a t) (q : F) (r : ℕ) (ks : List ℕ) :
    elemRow (pairY a) q t 1 r ks =
      testC a q t r (deletedTest a (pairProductPoly F (Fintype.card κ-1) ks)) := by
  rw [elemRow, finiteRow_C L, deletedTest_pairProduct L.pair]

end
end BCMacdonald.Ward

/-! Naturality of the Newton polynomials under extension of scalars. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F G : Type*} [Field F] [Field G] (φ : F →+* G)

theorem map_pair_cheb (d j : ℕ) :
    φ ((cheb (2:F) 1 0 d).coeff j) = (cheb (2:G) 1 0 d).coeff j := by
  rw [← Polynomial.coeff_map, cheb_map, map_ofNat, map_one, map_zero]

theorem map_ySumPoly (b d : ℕ) : MvPolynomial.map φ (ySumPoly F b d) = ySumPoly G b d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [ySumPoly, ySumPoly]
    split
    · rw [MvPolynomial.map_C, map_natCast]
    · rw [map_sub, MvPolynomial.map_X, map_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.map_C, map_pair_cheb, ih _ (mem_range.mp j.property)]

theorem map_pairElemPoly (b d : ℕ) :
    MvPolynomial.map φ (pairElemPoly F b d) = pairElemPoly G b d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [pairElemPoly, pairElemPoly]
    split
    · rw [map_one]
    · rw [map_mul, MvPolynomial.map_C, map_inv₀, map_natCast, map_mul, map_pow,
        map_neg, map_one, map_sum]
      congr 1
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < d
      · rw [dif_pos hj, dif_pos hj, map_mul, map_mul, map_pow, map_neg, map_one, ih _ hj,
          map_ySumPoly]
      · rw [dif_neg hj, dif_neg hj, map_zero]

theorem map_pairProductPoly (b : ℕ) (ks : List ℕ) :
    MvPolynomial.map φ (pairProductPoly F b ks) = pairProductPoly G b ks := by
  induction ks with
  | nil => simp [pairProductPoly]
  | cons d ks ih =>
    change MvPolynomial.map φ (pairElemPoly F b d * pairProductPoly F b ks) = _
    rw [map_mul, map_pairElemPoly, ih]
    rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward.LevelScalars
open Finset MvPolynomial Kernel.Formal
noncomputable section

variable {n m e : ℕ} {F : Type*} [Field F] [CharZero F] (A : LevelScalars n F)

def powerTest (m e r : ℕ) (f : MvPolynomial ℕ F) : K n :=
  let g := deletedTest (coords n) (MvPolynomial.map A.torusMap f)
  if e = 0 then testB (coords n) (Q n) (Q n^m) r g
  else testC (coords n) (Q n) (Q n^m) r g

end
end BCMacdonald.Ward.LevelScalars

namespace BCMacdonald.Ward
open MvPolynomial Finset SD3.Graded Kernel.Formal
noncomputable section

variable {n m e : ℕ}

def otherMon (i : Fin n × Bool) (d : ℕ →₀ ℕ) : Poly n :=
  ∏ k ∈ d.support, otherPower i (k+1) ^ d k

theorem twist_otherMon (i : Fin n × Bool) (d : ℕ →₀ ℕ) :
    twist (dir i) (otherMon i d) = otherMon i d := by
  simp only [otherMon, map_prod, map_pow, twist_otherPower]

theorem embed_otherMon (i : Fin n × Bool) (d : ℕ →₀ ℕ) :
    embed (otherMon i d) = d.prod (fun k j =>
      (deletePair (pairPowers univ (coords n)) (coords n i) k)^j) := by
  simp only [otherMon, map_prod, map_pow, embed_otherPower, Finsupp.prod, deletePair, pairPowers,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem deletedTest_monomial (d : ℕ →₀ ℕ) (c : K n) (i : Fin n × Bool) :
    deletedTest (coords n) (monomial d c) i = c * embed (otherMon i d) := by
  rw [deletedTest, eval_monomial, embed_otherMon]

namespace LevelScalars
variable {F : Type*} [Field F] (A : LevelScalars n F)

theorem powerTest_add (m e r : ℕ) (f g : MvPolynomial ℕ F) :
    A.powerTest m e r (f+g) = A.powerTest m e r f + A.powerTest m e r g := by
  simp only [powerTest, map_add]
  split <;> simp only [testB, testC, deletedTest, map_add, mul_add, add_mul, sum_add_distrib]

theorem powerTest_monomial (hm : 0 < m) (he : e = 0 ∨ e = 1) (r : ℕ)
    (d : ℕ →₀ ℕ) (c : F) :
    ClearedCT (embed (base n (1+e) m) * A.powerTest m e r (monomial d c)) 0 := by
  have hh (w : K n) (h : Vanishes w) : ClearedCT (A.torusMap c * w) 0 := by
    simpa only [mul_zero] using h.cleared.mul_scalar (A.matched c)
  rcases he with rfl | rfl
  · have h := hh _ (testB_vanishes hm r (fun i : Fin n × Bool => otherMon i d)
      (fun i => twist_otherMon i d))
    refine Eq.mpr (congrArg (fun w : K n => ClearedCT w 0) ?_) h
    change embed (base n 1 m) * testB (coords n) (Q n) (Q n^m) r
      (deletedTest (coords n) (MvPolynomial.map A.torusMap (monomial d c))) = _
    simp only [MvPolynomial.map_monomial, testB, deletedTest_monomial, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  · have h := hh _ (testC_vanishes m r (fun i : Fin n × Bool => otherMon i d)
      (fun i => twist_otherMon i d))
    refine Eq.mpr (congrArg (fun w : K n => ClearedCT w 0) ?_) h
    change embed (base n 2 m) * testC (coords n) (Q n) (Q n^m) r
      (deletedTest (coords n) (MvPolynomial.map A.torusMap (monomial d c))) = _
    simp only [MvPolynomial.map_monomial, testC, deletedTest_monomial, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

theorem powerTest_zero (hm : 0 < m) (he : e = 0 ∨ e = 1) (r : ℕ)
    (f : MvPolynomial ℕ F) :
    ClearedCT (embed (base n (1+e) m) * A.powerTest m e r f) 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c => exact A.powerTest_monomial hm he r d c
  | add f g hf hg =>
    rw [powerTest_add, mul_add]
    simpa only [add_zero] using hf.add hg

end LevelScalars
end
end BCMacdonald.Ward

/-! The two-sided recurrence implements the finite-rank extraction
on arbitrary finite Laurent numerators after cancelling the q-factor. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F]

def laurentAt (h : ℤ →₀ F) (z : F) := h.sum fun k c => c * z^k

def correctedSum (p : ℕ → F) (t T : F) (h : ℤ →₀ F) :=
  h.sum fun k c => c * correctedMode p t T k

def cancelPower (q x : F) (r : ℕ) :=
  x * ∑ j ∈ range r, x^j * (q*x⁻¹)^(r-1-j)

theorem cancelPower_eq (q x : F) (hx : x ≠ 0) (r : ℕ) :
    (1-q/x^2)*cancelPower q x r = x^r - (q*x⁻¹)^r := by
  have hx' : (1-q/x^2)*x = x-q*x⁻¹ := by field_simp
  rw [← testPower_B q 1 x r, testPower, cancelPower, ← mul_assoc, hx', pow_zero, mul_one]

theorem cancelPower_C (q t x : F) (hx : x ≠ 0) (r : ℕ) :
    (1-q*t/x^2)*cancelPower q x r = testPower q t 1 r x := by
  rw [testPower, cancelPower, ← mul_assoc, pow_one]
  congr 1
  field_simp

variable [Fintype κ] [DecidableEq κ] [CharZero F] {a : κ × Bool → F} {t : F}

theorem correctedSum_eq (L : PairData a t) (h : ℤ →₀ F) :
    correctedSum (ps a) t (t ^ Fintype.card κ) h =
      (1-t) * ∑ i, laurentAt h (a i) * (a i)^2 / ((a i)^2-t) * weight univ a t i := by
  unfold correctedSum ps
  simp only [Finsupp.sum, correctedMode_eq L, laurentAt, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem correctedSum_B (L : PairData a t) (h : ℤ →₀ F) (q : F) (r : ℕ) (f : κ × Bool → F)
    (hh : ∀ i, laurentAt h (a i) =
      (1-t/a i)*(1+1/a i)*(1-q/(a i)^2)*cancelPower q (a i) r * f i) :
    correctedSum (ps a) t (t ^ Fintype.card κ) h = (1-t) * testB a q t r f := by
  rw [correctedSum_eq L, testB]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hh, mul_assoc _ (1-q/(a i)^2), cancelPower_eq q _ (pair_ne_zero a L.pair i),
    shortWeight]
  field_simp [pair_ne_zero a L.pair i, sub_ne_zero.mpr (L.edge i)]

theorem correctedSum_C (L : PairData a t) (h : ℤ →₀ F) (q : F) (r : ℕ) (f : κ × Bool → F)
    (hh : ∀ i, laurentAt h (a i) =
      (1-t/(a i)^2)*(1-q*t/(a i)^2)*cancelPower q (a i) r * f i) :
    correctedSum (ps a) t (t ^ Fintype.card κ) h = (1-t) * testC a q t r f := by
  rw [correctedSum_eq L, testC]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hh, mul_assoc _ (1-q*t/(a i)^2), cancelPower_C q t _ (pair_ne_zero a L.pair i),
    testPower, pow_one]
  field_simp [pair_ne_zero a L.pair i, sub_ne_zero.mpr (L.edge i)]

end
end BCMacdonald.Ward
