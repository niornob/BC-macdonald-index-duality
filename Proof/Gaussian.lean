import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Proof.RankMoments

namespace BCMacdonald.Ward
noncomputable section

/-- A unique normalized annihilator gives actual finite preimages
modulo constants. No basis survives specialization in this argument. -/
theorem normalized_preimage {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : V →ₗ[K] V) (u : V) (M : V →ₗ[K] K) (hm : M u = 1) (hz : ∀ f, M (D f) = 0)
    (hu : ∃! L : V →ₗ[K] K, L u = 1 ∧ ∀ f, L (D f) = 0) (f : V) :
    ∃ g, D g = f - M f • u := by
  change f - M f • u ∈ LinearMap.range D
  by_contra he
  obtain ⟨L,hL,hD⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have hL0 (g : V) : L (D g) = 0 := by
    have H : L (D g) ∈ (LinearMap.range D).map L := ⟨_,⟨g,rfl⟩,rfl⟩
    rwa [hD,Submodule.mem_bot] at H
  have hh : L + (1-L u) • M = M := by
    apply hu.unique _ ⟨hm,hz⟩
    constructor
    · simp [hm]
    · intro g
      simp [hz,hL0]
  have hw := DFunLike.congr_fun hh f
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw
  apply hL
  rw [map_sub,map_smul,smul_eq_mul]
  linear_combination hw

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- The rank-zero transform with arbitrary Laurent multiplier. -/
def initialRow (t : F) (a : AddMonoidAlgebra F ℤ) (f : MvPolynomial ℕ F) :=
  polynomialRow 1 t 0 (a * lp (-1)) 1 f

omit [CharZero F] in
theorem eval_initialRow (t : F) (a : AddMonoidAlgebra F ℤ) (f : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (initialRow t a f) = modeMap (powerInput x) t 0 (a * liftDeleted (powerInput x) f) := by
  rw [initialRow, eval_polynomialRow, wardRow, testNumerL, powerNumerL_one, mul_assoc a,
    lp_mul, show (-1:ℤ)+1=0 by decide, lp_zero, mul_one]

theorem initialRow_eq (q t : F) (b : AddMonoidAlgebra F ℤ) (r : ℕ) (f : MvPolynomial ℕ F) :
    polynomialRow q t 0 b r f = initialRow t (b * powerNumerL q r) f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_polynomialRow, eval_initialRow]
  rfl

variable (t : F) (a b : AddMonoidAlgebra F ℤ) (f g : MvPolynomial ℕ F)

theorem initialRow_add : initialRow t (a+b) f = initialRow t a f + initialRow t b f := by
  apply MvPolynomial.funext
  intro x
  simp only [map_add, eval_initialRow, add_mul]

theorem initialRow_scale (c : F) :
    initialRow t (lc c * a) f = C c * initialRow t a f := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_C, eval_initialRow, eval_initialRow, mul_assoc, modeMap_lc_mul]

theorem initialRow_plus : initialRow t a (f+g) = initialRow t a f + initialRow t a g := by
  apply MvPolynomial.funext
  intro x
  simp only [map_add, eval_initialRow, mul_add]

theorem initialRow_const (c : F) :
    initialRow t a (C c) = C c * initialRow t a 1 := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_C, eval_initialRow, eval_initialRow, map_one, mul_one,
    liftDeleted, eval₂Hom_C, mul_comm, modeMap_lc_mul]

theorem initialRow_zero : initialRow t a 0 = 0 := by
  apply MvPolynomial.funext
  intro x
  simp only [eval_initialRow, map_zero, mul_zero]

theorem initialRow_X (i : ℕ) :
    initialRow t a (f * X i) = X i * initialRow t a f -
      initialRow t (a * lp (i+1)) f - initialRow t (a * lp (-(i+1))) f := by
  apply MvPolynomial.funext
  intro x
  have hx : liftDeleted (powerInput x) (X i) =
      lc (x i) - (lp 1)^(i+1) - (lp (-1))^(i+1) := by
    rw [liftDeleted, eval₂Hom_X']
    rfl
  simp only [map_sub, map_mul, eval_initialRow, eval_X, hx,
    lp_pow, Nat.cast_add, Nat.cast_one, mul_one, mul_neg]
  rw [← mul_assoc, mul_sub, mul_sub, map_sub, map_sub,
    mul_comm _ (lc (x i)), modeMap_lc_mul, mul_right_comm a _ (lp _), mul_right_comm a _ (lp (-(↑i+1)))]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def initU (t : F) (k : ℤ) := initialRow t (lp k) 1

def initA (t : F) (k : ℤ) : MvPolynomial ℕ F :=
  if 0 ≤ k then vertexA t k.toNat else 0

omit [CharZero F] in
theorem eval_initU (t : F) (k : ℤ) (x : ℕ → F) :
    eval x (initU t k) = correctedMode (powerInput x) t 0 k := by
  rw [initU, eval_initialRow, map_one, mul_one, modeMap_lp]

theorem initU_step {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) (k : ℤ) :
    initU t k - C t * initU t (k-2) = initA t k := by
  apply MvPolynomial.funext
  intro x
  have H := correctedMode_step (powerInput x) ht 0 (k-2)
  rw [sub_add_cancel, spectrum_tails ht h1, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at H
  rw [map_sub, map_mul, eval_C, eval_initU, eval_initU, H]
  cases k <;> simp [initA, oneTail, eval_vertexA]

theorem initU_zero (t : F) : initU t 0 = 1 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_initU, correctedMode_zero, sub_zero, map_one]

theorem initU_lt {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) {k : ℤ} (hk : k < 0) :
    initU t k = 0 := by
  suffices H : ∀ i : ℕ, initU t (-1-(i:ℤ)) = 0 by
    simpa only [show (-1:ℤ)-↑(-1-k).toNat = k by omega] using H (-1-k).toNat
  intro i
  induction i using Nat.twoStepInduction with
  | zero =>
    apply MvPolynomial.funext
    intro x
    simp [eval_initU, correctedMode_neg_one]
  | one =>
    have H := initU_step ht h1 0
    rw [initU_zero, initA, if_pos le_rfl, Int.toNat_zero, vertexA_zero,
      sub_eq_self, mul_eq_zero] at H
    exact H.resolve_left (C_ne_zero.mpr ht)
  | more i ih _ =>
    have H := initU_step ht h1 (-1-i)
    rw [ih, initA, if_neg (by omega), zero_sub, neg_eq_zero, mul_eq_zero] at H
    rw [show (-1:ℤ)-↑(i+2) = -1-↑i-2 by omega]
    exact H.resolve_left (C_ne_zero.mpr ht)

theorem pderiv_initA (t : F) (j : ℕ) (k : ℤ) :
    pderiv j (initA t k) = C ((1-t^(j+1))/((j+1:ℕ):F)) * initA t (k-(j+1)) := by
  unfold initA
  by_cases h : 0 ≤ k-(j+1)
  · rw [if_pos h, if_pos (by omega), show k.toNat = (k-(j+1)).toNat + (j+1) by omega,
      pderiv_vertexA_power]
  rw [if_neg h, mul_zero]
  split
  · exact pderiv_vertexA_lt _ _ _ (by omega)
  · exact map_zero _

theorem pderiv_initU {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) (j : ℕ) (k : ℤ) :
    pderiv j (initU t k) = C ((1-t^(j+1))/((j+1:ℕ):F)) * initU t (k-(j+1)) := by
  induction k using WellFounded.induction (measure (fun k : ℤ => k.toNat)).wf with
  | h k ih =>
    by_cases hk : k ≤ 0
    · rw [initU_lt ht h1 (show k-((j:ℤ)+1) < 0 by omega), mul_zero]
      rcases hk.eq_or_lt with he|hl
      · rw [he, initU_zero, pderiv_one]
      · rw [initU_lt ht h1 hl, map_zero]
    have H := congrArg (pderiv j) (initU_step ht h1 k)
    rw [map_sub, pderiv_C_mul, pderiv_initA, ih (k-2) (by change (k-2).toNat < k.toNat; omega),
      show k-2-(↑j+1) = k-(↑j+1)-2 by omega] at H
    rw [← initU_step ht h1] at H
    linear_combination H

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {t : F} (ht : t ≠ 0) (h1 : t ≠ 1)
include ht h1

theorem pderiv_initial_one (j : ℕ) (a : AddMonoidAlgebra F ℤ) :
    pderiv j (initialRow t a 1) =
    C ((1-t^(j+1))/((j+1:ℕ):F)) * initialRow t (a * lp (-(j+1))) 1 := by
  induction a using Finsupp.induction_linear with
  | zero =>
    have h : initialRow t 0 1 = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [eval_initialRow, zero_mul, map_zero]
    rw [zero_mul, h, map_zero, mul_zero]
  | add a b ha hb =>
    rw [initialRow_add, map_add, ha, hb, add_mul, initialRow_add, mul_add]
  | single k v =>
    change pderiv j (initialRow t (AddMonoidAlgebra.single k v) 1) =
      C ((1-t^(j+1))/((j+1:ℕ):F)) * initialRow t (AddMonoidAlgebra.single k v * lp (-(j+1))) 1
    rw [← lc_mul_lp, initialRow_scale, pderiv_C_mul, mul_assoc, lp_mul, ← sub_eq_add_neg,
      initialRow_scale, ← initU, ← initU, pderiv_initU ht h1, mul_left_comm]

theorem pderiv_initialRow (j : ℕ) (a : AddMonoidAlgebra F ℤ) (f : MvPolynomial ℕ F) :
    pderiv j (initialRow t a f) =
    C ((1-t^(j+1))/((j+1:ℕ):F)) * initialRow t (a * lp (-(j+1))) f +
      initialRow t a (pderiv j f) := by
  induction f using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [initialRow_const, pderiv_C_mul, pderiv_initial_one ht h1, pderiv_C,
      initialRow_zero, add_zero, initialRow_const, mul_left_comm]
  | add f g hf hg =>
    rw [initialRow_plus, map_add, hf, hg, map_add, initialRow_plus, initialRow_plus]
    ring
  | mul_X f i ih =>
    rw [initialRow_X, map_sub, map_sub, pderiv_mul, ih, ih, ih, pderiv_mul,
      initialRow_plus, initialRow_X, initialRow_X,
      mul_right_comm a (lp (i+1)) (lp (-(j+1))),
      mul_right_comm a (lp (-(i+1))) (lp (-(j+1)))]
    by_cases h : i = j
    · rw [h, pderiv_X_self, mul_one]
      ring
    · rw [pderiv_X_of_ne h, mul_zero, initialRow_zero]
      ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def gaussVar (q t : F) (i : ℕ) :=
  (1-q^(i+1)) / ((1-t^(i+1))/((i+1:ℕ):F))

/-- The two Gaussian identities used to prove all rank-zero Ward tests. -/
structure GaussianLaw (q t : F) (μ : ℕ → F) (J : MvPolynomial ℕ F →ₗ[F] F) : Prop where
  one : J 1 = 1
  step : ∀ i f, J (X i * f) = μ i * J f + gaussVar q t i * J (pderiv i f)
  reg : ∀ n : ℕ, 0 < n → 1 - t^n ≠ 0

variable {q t : F} {μ : ℕ → F} {J : MvPolynomial ℕ F →ₗ[F] F}

omit [CharZero F] in
theorem GaussianLaw.t_one (h : GaussianLaw q t μ J) : t ≠ 1 := by
  intro he
  simpa [he] using h.reg 1 (by decide)

theorem GaussianLaw.scale (h : GaussianLaw q t μ J) (i : ℕ) :
    gaussVar q t i * ((1-t^(i+1))/((i+1:ℕ):F)) = 1-q^(i+1) :=
  div_mul_cancel₀ _ (div_ne_zero (h.reg _ i.succ_pos) (Nat.cast_ne_zero.mpr i.succ_ne_zero))

omit [CharZero F] in
theorem initial_linear (J : MvPolynomial ℕ F →ₗ[F] F) (c : F) (f : MvPolynomial ℕ F) :
    J (C c * f) = c * J f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem GaussianLaw.insert (h : GaussianLaw q t μ J) (ht : t ≠ 0)
    (a : AddMonoidAlgebra F ℤ) (i : ℕ) (f : MvPolynomial ℕ F) :
    J (initialRow t a (f * X i)) = μ i * J (initialRow t a f) +
      gaussVar q t i * J (initialRow t a (pderiv i f)) -
      J (initialRow t (a * (lp (i+1) + lc (q^(i+1)) * lp (-(i+1)))) f) := by
  rw [initialRow_X, map_sub, map_sub, h.step, pderiv_initialRow ht h.t_one,
    map_add, initial_linear, mul_add, ← mul_assoc (gaussVar q t i), h.scale,
    mul_add a, mul_left_comm a (lc _) _, initialRow_add, initialRow_scale, map_add, initial_linear]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open PowerSeries
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def initialSeries (J : MvPolynomial ℕ F →ₗ[F] F) (t : F) :=
  mk (fun n => J (initU t n))

variable {q t : F} (J : MvPolynomial ℕ F →ₗ[F] F)

theorem zcoeff_initial (ht : t ≠ 0) (h1 : t ≠ 1) (k : ℤ) :
    zcoeff (initialSeries J t) k = J (initU t k) := by
  by_cases hk : 0 ≤ k
  · rw [zcoeff, if_pos hk, initialSeries, coeff_mk, Int.toNat_of_nonneg hk]
  · rw [zcoeff, if_neg hk, initU_lt ht h1 (lt_of_not_ge hk), map_zero]

theorem initialSeries_step (ht : t ≠ 0) (h1 : t ≠ 1) :
    (1-C t * X^2) * initialSeries J t = mk (fun n => J (vertexA t n)) := by
  apply PowerSeries.ext
  intro n
  rw [← zcoeff_nat, sub_mul, one_mul, mul_assoc, zcoeff_sub, zcoeff_const,
    zcoeff_pow, zcoeff_initial J ht h1, zcoeff_initial J ht h1, coeff_mk,
    ← initial_linear, ← map_sub]
  simpa [initA] using congrArg J (initU_step ht h1 (n:ℤ))

theorem initialSeries_pair (ht : t ≠ 0) (h1 : t ≠ 1) (a : AddMonoidAlgebra F ℤ) :
    J (initialRow t a 1) = pairing false (initialSeries J t) 0 a := by
  induction a using Finsupp.induction_linear with
  | zero =>
    have H : initialRow t 0 1 = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [eval_initialRow, zero_mul, map_zero]
    rw [H, map_zero, map_zero]
  | add a b ha hb => rw [initialRow_add, map_add, ha, hb, map_add]
  | single k v =>
    change J (initialRow t (AddMonoidAlgebra.single k v) 1) =
      pairing false (initialSeries J t) 0 (AddMonoidAlgebra.single k v)
    rw [pairing_single, add_zero, ← lc_mul_lp, initialRow_scale, initial_linear,
      ← initU, zcoeff_initial J ht h1]
    rfl

omit [CharZero F] in
theorem pairing_cancel (q : F) (r : ℕ) :
    pairing false (1-C q * X^2) 0 (powerNumerL q r) = 0 := by
  have H := pairing_down false (1 : PowerSeries F) 0 q 2 (powerNumerL q r)
  simp only [Bool.false_eq_true, if_false, mul_one, powerNumerL_cancel] at H
  rw [← H, map_sub, mul_pow, ← map_pow, lp_pow, lp_pow, mul_one, lc_mul_lp,
    lp, pairing_single, pairing_single]
  cases r with
  | zero => simp [side]
  | succ r =>
    simp [side, zcoeff, coeff_one]
    omega

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- The nonzero entries of this sequence start at positive even indices. -/
def doubled (u : ℕ → F) (n : ℕ) := if n%2 = 0 then u (n/2) else 0

omit [CharZero F] in
theorem doubled_sum (u c : ℕ → F) (n : ℕ) :
    (∑ i ∈ range n, if n-i ≤ i then u (n-i) * c (i-(n-i)) else 0) =
      ∑ i ∈ range n, doubled u (n-i) * c i := by
  simp only [doubled, ite_mul, zero_mul, ← sum_filter]
  refine sum_bij' (fun i _ => i-(n-i)) (fun k _ => k+(n-k)/2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := mem_filter.mp hi
    have H := mem_range.mp h.1
    have H' := h.2
    simp only [mem_filter, mem_range]
    constructor <;> omega
  · intro k hk
    have h := mem_filter.mp hk
    have H := mem_range.mp h.1
    have H' := h.2
    simp only [mem_filter, mem_range]
    constructor <;> omega
  · intro i hi
    dsimp only
    simp only [mem_filter, mem_range] at hi
    omega
  · intro k hk
    dsimp only
    simp only [mem_filter, mem_range] at hk
    omega
  · intro i hi
    dsimp only
    simp only [mem_filter, mem_range] at hi
    rw [show (n-(i-(n-i)))/2 = n-i by omega]

/-- A finite version of completing the square for the vertex kernel. -/
theorem gaussian_newton (t : F) (μ κ : ℕ → F) (J : MvPolynomial ℕ F →ₗ[F] F)
    (hs : ∀ i f, J (X i * f) = μ i * J f + κ i * J (pderiv i f)) (n : ℕ) :
    (n:F)*J (vertexA t n) = ∑ i ∈ range n,
      ((1-t^(n-i))*μ (n-i-1) +
        doubled (fun j => (1-t^j)*(κ (j-1)*((1-t^j)/(j:F)))) (n-i)) * J (vertexA t i) := by
  let d := fun j : ℕ => (1-t^j)*(κ (j-1)*((1-t^j)/(j:F)))
  rw [← initial_linear, vertexA_newton, map_sum]
  simp only [add_mul, sum_add_distrib]
  rw [← doubled_sum d (fun i => J (vertexA t i)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hn : n-i-1+1 = n-i := by omega
  rw [mul_left_comm, initial_linear, mul_comm (vertexA t i), hs]
  by_cases h : n-i ≤ i
  · have he : i = (i-(n-i))+(n-i-1+1) := by omega
    have H := pderiv_vertexA_power t (n-i-1) (i-(n-i))
    rw [← he, hn] at H
    rw [if_pos h, H, initial_linear]
    dsimp [d]
    ring
  · rw [if_neg h, pderiv_vertexA_lt t (n-i-1) i (by omega), map_zero]
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset PowerSeries
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- Euler logarithmic data, indexed from one. The zeroth entry is ignored. -/
def logSeries (z : ℕ → F) := Kernel.series 0 0 (fun i => z (i+1))

theorem logSeries_mul {z u w : ℕ → F} (h : ∀ n : ℕ, 0 < n → z n + u n = w n) :
    logSeries z * logSeries u = logSeries w := by
  unfold logSeries
  rw [← Kernel.series_add]
  congr 1
  funext i
  exact h _ i.succ_pos

theorem logSeries_eq {z : ℕ → F} (c : ℕ → F) (h0 : c 0 = 1)
    (h : ∀ n : ℕ, (n:F)*c n = ∑ i ∈ range n, z (n-i) * c i) :
    mk c = logSeries z := by
  apply Kernel.unique
  · rw [constantCoeff_mk, h0]
  apply PowerSeries.ext
  intro n
  rw [Kernel.coeff_euler, Kernel.coeff_driver_mul, coeff_mk, h]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [coeff_mk, show n-i-1+1 = n-i by omega, Shifts.scale, zero_pow (by omega : n-i ≠ 0),
    sub_zero, div_one, one_mul, mul_comm]

omit [CharZero F] in
theorem log_driver (z : ℕ → F) (i : ℕ) :
    coeff (i+1) (Kernel.driver 0 0 (fun j => z (j+1))) = z (i+1) := by
  simp [Kernel.driver, Shifts.scale]

theorem log_linear (a : F) : logSeries (fun n => -a^n) = 1 - C a * X := by
  symm
  apply Kernel.unique
  · simp
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [Kernel.coeff_euler, map_sub, map_sub, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero => simp [Kernel.driver]
  | succ n =>
    rw [log_driver (fun n => -a^n), coeff_succ_X_mul]
    cases n with
    | zero => simp [Kernel.driver]
    | succ n =>
      rw [log_driver (fun n => -a^n), pow_succ a (n+1)]
      simp [coeff_X, coeff_one]
      ring

theorem log_quadratic (a : F) :
    logSeries (doubled (fun j => -2*a^j)) = 1 - C a * X^2 := by
  symm
  apply Kernel.unique
  · simp
  rw [sub_mul, one_mul, mul_assoc, sq X, mul_assoc X]
  apply PowerSeries.ext
  intro n
  rw [Kernel.coeff_euler, map_sub, map_sub, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero => simp [Kernel.driver]
  | succ n =>
    rw [log_driver, coeff_succ_X_mul, coeff_succ_X_mul]
    cases n with
    | zero => simp [doubled]
    | succ n =>
      rw [coeff_succ_X_mul]
      cases n with
      | zero => norm_num [doubled, Kernel.driver]
      | succ n =>
        rw [log_driver]
        simp only [doubled, show (n+1+1+1)/2=(n+1)/2+1 by omega,
          show (n+1+1+1)%2=(n+1)%2 by omega, pow_succ a ((n+1)/2)]
        simp [coeff_X, coeff_one]
        split <;> ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def gaussMean (q t δ : F) (i : ℕ) :=
  -δ + (2*δ-1) * doubled (fun j => (1-t^j)*(1+q^j)/(1-t^(2*j))) (i+1)

def gaussLog (q t δ : F) (n : ℕ) :=
  (1-t^n) * gaussMean q t δ (n-1) +
    doubled (fun j => (1-t^j)*(1-q^j)) n

variable {q t δ : F} {J : MvPolynomial ℕ F →ₗ[F] F}

theorem GaussianLaw.series (h : GaussianLaw q t (gaussMean q t δ) J) :
    PowerSeries.mk (fun n => J (vertexA t n)) = logSeries (gaussLog q t δ) := by
  refine logSeries_eq _ (by rw [vertexA_zero, h.one]) fun n => ?_
  rw [gaussian_newton t _ _ _ h.step]
  apply sum_congr rfl
  intro i hi
  simp only [gaussLog, doubled]
  split
  · have hj : 0 < (n-i)/2 := by have := mem_range.mp hi; omega
    have H := h.scale ((n-i)/2-1)
    rw [Nat.sub_add_cancel hj] at H
    rw [H]
  · rfl

omit [CharZero F] in
theorem gaussLog_even (q δ : F) (ht : ∀ n : ℕ, 0 < n → 1-t^n ≠ 0) (j : ℕ) (hj : 0 < j) :
    gaussLog q t δ (2*j) = (t^(2*j)-1)*δ +
      (1-t^j)*((2*δ-1)*(1+q^j)+(1-q^j)) := by
  simp only [gaussLog, gaussMean, Nat.sub_add_cancel (by omega : 1 ≤ 2*j),
    doubled, show 2*j%2 = 0 by omega, if_true, show 2*j/2=j by omega]
  have h := ht (2*j) (by omega)
  field_simp
  ring

omit [CharZero F] in
theorem gaussLog_odd (q t δ : F) (j : ℕ) :
    gaussLog q t δ (2*j+1) = (t^(2*j+1)-1)*δ := by
  simp only [gaussLog, gaussMean, Nat.add_sub_cancel, doubled,
    if_neg (by omega : (2*j+1)%2 ≠ 0)]
  ring

theorem logSeries_C (q : F) (ht : ∀ n : ℕ, 0 < n → 1-t^n ≠ 0) :
    logSeries (gaussLog q t 0) * (1 - PowerSeries.C (q*t) * PowerSeries.X^2) =
      1 - PowerSeries.C q * PowerSeries.X^2 := by
  rw [← log_quadratic, ← log_quadratic]
  apply logSeries_mul
  intro n hn
  by_cases he : n%2=0
  · obtain ⟨j,rfl⟩ : ∃ j, n=2*j := ⟨n/2, by omega⟩
    rw [gaussLog_even q 0 ht j (by omega)]
    simp only [doubled, he, if_true, show 2*j/2=j by omega, mul_pow]
    ring
  · obtain ⟨j,rfl⟩ : ∃ j, n=2*j+1 := ⟨n/2, by omega⟩
    simp [gaussLog_odd, doubled]

theorem logSeries_B (q : F) (ht : ∀ n : ℕ, 0 < n → 1-t^n ≠ 0) :
    logSeries (gaussLog q t 1) * (1 - PowerSeries.C t * PowerSeries.X) *
      (1 + PowerSeries.X) = 1 - PowerSeries.C t * PowerSeries.X^2 := by
  have H : (1 + PowerSeries.X : PowerSeries F) = 1 - PowerSeries.C (-1) * PowerSeries.X := by
    simp
  rw [H, ← log_linear, ← log_linear, ← log_quadratic, mul_assoc,
    logSeries_mul (w := fun n => -t^n + -(-1:F)^n) (fun n _ => rfl)]
  apply logSeries_mul
  intro n hn
  by_cases he : n%2=0
  · obtain ⟨j,rfl⟩ : ∃ j, n=2*j := ⟨n/2, by omega⟩
    rw [gaussLog_even q 1 ht j (by omega), pow_mul (-1:F) 2 j]
    simp only [doubled, he, if_true, show 2*j/2=j by omega, neg_sq, one_pow]
    ring
  · obtain ⟨j,rfl⟩ : ∃ j, n=2*j+1 := ⟨n/2, by omega⟩
    rw [gaussLog_odd, pow_succ (-1:F), pow_mul (-1:F)]
    simp [doubled]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open PowerSeries
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t : F} {J : MvPolynomial ℕ F →ₗ[F] F}

theorem GaussianLaw.const_C (h : GaussianLaw q t (gaussMean q t 0) J) (ht : t ≠ 0) (r : ℕ) :
    J (initialRow t (boundaryL q t 1 * powerNumerL q r) 1) = 0 := by
  rw [initialSeries_pair J ht h.t_one, boundaryL, if_neg (by decide : (1:ℕ) ≠ 0),
    mul_assoc, pairing_down, pairing_down]
  simp only [Bool.false_eq_true, if_false, initialSeries_step J ht h.t_one, h.series]
  rw [mul_comm, logSeries_C q h.reg, pairing_cancel]

theorem GaussianLaw.const_B (h : GaussianLaw q t (gaussMean q t 1) J) (ht : t ≠ 0) (r : ℕ) :
    J (initialRow t (boundaryL q t 0 * powerNumerL q r) 1) = 0 := by
  have H := h.series
  rw [← initialSeries_step J ht h.t_one] at H
  have H' := logSeries_B q h.reg
  rw [← H, mul_assoc (1 - C t * X^2), mul_assoc (1 - C t * X^2)] at H'
  have hn : (1 - C t * X^2 : PowerSeries F) ≠ 0 := by
    intro he
    simpa using congrArg constantCoeff he
  have he := mul_left_cancel₀ hn (H'.trans (mul_one _).symm)
  have L : (1+lp (-1) : AddMonoidAlgebra F ℤ) = 1-lc (-1) * lp (-1)^1 := by simp
  rw [initialSeries_pair J ht h.t_one, boundaryL, if_pos rfl, L, mul_assoc, mul_assoc,
    ← pow_one (lp (-1) : AddMonoidAlgebra F ℤ), pairing_down]
  simp only [Bool.false_eq_true, if_false, pow_one]
  rw [← pow_one (lp (-1) : AddMonoidAlgebra F ℤ), pairing_down]
  simp only [Bool.false_eq_true, if_false, pow_one, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
  rw [pairing_down]
  have hh : (1+X) * ((1-C t * X) * initialSeries J t) = 1 := by
    refine Eq.trans ?_ he
    ac_rfl
  simp only [Bool.false_eq_true, if_false, hh, mul_one, pairing_cancel]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private def derivSeq : List ℕ → MvPolynomial ℕ K → MvPolynomial ℕ K
  | [], f => f
  | i :: s, f => derivSeq s (pderiv i f)

omit [CharZero K] in
private theorem derivSeq_add (s : List ℕ) (f g : MvPolynomial ℕ K) :
    derivSeq s (f+g) = derivSeq s f + derivSeq s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons i s ih => rw [derivSeq, map_add, ih]; rfl

omit [CharZero K] in
private theorem derivSeq_zero (s : List ℕ) : derivSeq s (0 : MvPolynomial ℕ K) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [derivSeq, map_zero, ih]

omit [CharZero K] in
theorem pderiv_induction {P : MvPolynomial ℕ K → Prop}
    (hc : ∀ c, P (C c))
    (ha : ∀ f g, P f → P g → P (f + g))
    (hm : ∀ f i, P f → P (pderiv i f) → P (f * X i))
    (f : MvPolynomial ℕ K) : P f := by
  suffices H : ∀ s, P (derivSeq s f) from H []
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro s
    cases s with
    | nil => exact hc c
    | cons j s =>
      rw [derivSeq, pderiv_C, derivSeq_zero]
      simpa using hc 0
  | add f g hf hg =>
    intro s
    rw [derivSeq_add]
    exact ha _ _ (hf s) (hg s)
  | mul_X f i hf =>
    intro s
    induction s generalizing f with
    | nil => exact hm _ _ (hf []) (hf [i])
    | cons j s ih =>
      rw [derivSeq, pderiv_mul, derivSeq_add]
      apply ha
      · exact ih _ (fun l => hf (j::l))
      · by_cases h : i = j
        · rw [h, pderiv_X_self, mul_one]
          exact hf s
        · rw [pderiv_X_of_ne h, mul_zero, derivSeq_zero]
          simpa using hc 0

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {K : Type*} [Field K]

theorem powerNumerL_times (q : K) (r j : ℕ) :
    powerNumerL q r * (lp (j:ℤ) + lc (q^j) * lp (-(j:ℤ))) =
      powerNumerL q (r+j) + if j ≤ r then lc (q^j) * powerNumerL q (r-j)
        else -(lc (q^r) * powerNumerL q (j-r)) := by
  classical
  let f (m : ℕ) := lc (q^(r+j-1-m)) * lp ((2:ℤ)-(r+j)+2*m)
  have hpos (k : ℕ) (hk : k < r) :
      (lc (q^(r-1-k)) * lp ((2:ℤ)-r+2*k)) * lp (j:ℤ) = f (j+k) := by
    dsimp [f]
    rw [mul_assoc, lp_mul]
    have hn : r+j-1-(j+k) = r-1-k := by omega
    have hz : (2:ℤ)-r+2*k+j = (2:ℤ)-(r+j)+2*(j+k) := by omega
    rw [hn, hz]
  have hneg (k : ℕ) (hk : k < r) :
      (lc (q^(r-1-k)) * lp ((2:ℤ)-r+2*k)) *
        (lc (q^j) * lp (-(j:ℤ))) = f k := by
    dsimp [f]
    calc
      (lc (q^(r-1-k)) * lp ((2:ℤ)-r+2*k)) *
          (lc (q^j) * lp (-(j:ℤ))) =
          (lc (q^(r-1-k)) * lc (q^j)) *
            (lp ((2:ℤ)-r+2*k) * lp (-(j:ℤ))) := by ac_rfl
      _ = lc (q^(r-1-k) * q^j) * lp ((2:ℤ)-r+2*k-(j:ℤ)) := by
        rw [← map_mul, lp_mul]; simp only [sub_eq_add_neg]
      _ = lc (q^(r+j-1-k)) * lp ((2:ℤ)-(r+j)+2*k) := by
        have hn : (r-1-k)+j = r+j-1-k := by omega
        have hz : (2:ℤ)-r+2*k-(j:ℤ) = (2:ℤ)-(r+j)+2*k := by omega
        rw [← pow_add, hn, hz]
  have hprod : powerNumerL q r * (lp (j:ℤ) + lc (q^j) * lp (-(j:ℤ))) =
      (∑ k ∈ range r, f (j+k)) + ∑ k ∈ range r, f k := by
    calc
      _ = (∑ k ∈ range r,
          (lc (q^(r-1-k)) * lp ((2:ℤ)-r+2*k)) * lp (j:ℤ)) +
          ∑ k ∈ range r,
          (lc (q^(r-1-k)) * lp ((2:ℤ)-r+2*k)) * (lc (q^j) * lp (-(j:ℤ))) := by
            rw [powerNumerL_sum, sum_mul]
            simp_rw [mul_add]
            exact sum_add_distrib
      _ = _ := by
        rw [sum_congr rfl (fun k hk => hpos k (mem_range.mp hk)),
          sum_congr rfl (fun k hk => hneg k (mem_range.mp hk))]
  have hshift : (∑ k ∈ range r, f (j+k)) =
      (∑ m ∈ range (j+r), f m) - ∑ m ∈ range j, f m := by
    have hs := sum_range_add (f := f) j r
    rw [hs]
    abel
  have hbase : powerNumerL q r * (lp (j:ℤ) + lc (q^j) * lp (-(j:ℤ))) =
      (∑ m ∈ range (j+r), f m) + (∑ k ∈ range r, f k - ∑ m ∈ range j, f m) := by
    rw [hprod, hshift]
    abel
  have hcorr : (if j ≤ r then lc (q^j) * powerNumerL q (r-j)
      else -(lc (q^r) * powerNumerL q (j-r))) =
      (∑ k ∈ range r, f k) - ∑ m ∈ range j, f m := by
    by_cases hj : j ≤ r
    · rw [if_pos hj]
      have hsplit : (∑ m ∈ range r, f m) =
          (∑ m ∈ range j, f m) + ∑ k ∈ range (r-j), f (j+k) := by
        have hs := sum_range_add (f := f) j (r-j)
        rw [show j+(r-j)=r by omega] at hs
        exact hs
      have hq : lc (q^j) * powerNumerL q (r-j) =
          ∑ k ∈ range (r-j), f (j+k) := by
        rw [powerNumerL_sum, mul_sum]
        apply sum_congr rfl
        intro k hk
        have hk' : k < r-j := mem_range.mp hk
        dsimp [f]
        rw [Nat.cast_sub (by omega)]
        calc
          lc (q^j) * (lc (q^((r-j)-1-k)) * lp ((2:ℤ)-(r-j)+2*k)) =
              (lc (q^j) * lc (q^((r-j)-1-k))) * lp ((2:ℤ)-(r-j)+2*k) := by ac_rfl
          _ = lc (q^j * q^((r-j)-1-k)) * lp ((2:ℤ)-(r-j)+2*k) := by rw [← map_mul]
          _ = lc (q^(r+j-1-(j+k))) * lp ((2:ℤ)-(r+j)+2*(j+k)) := by
                congr 2
                · rw [← pow_add]
                  congr 1; omega
                · omega
      rw [hq, hsplit]
      abel
    · have hrj : r < j := by omega
      rw [if_neg hj]
      have hsplit : (∑ m ∈ range j, f m) =
          (∑ m ∈ range r, f m) + ∑ k ∈ range (j-r), f (r+k) := by
        have hs := sum_range_add (f := f) r (j-r)
        rw [show r+(j-r)=j by omega] at hs
        exact hs
      have hq : lc (q^r) * powerNumerL q (j-r) =
          ∑ k ∈ range (j-r), f (r+k) := by
        rw [powerNumerL_sum, mul_sum]
        apply sum_congr rfl
        intro k hk
        have hk' : k < j-r := mem_range.mp hk
        dsimp [f]
        rw [Nat.cast_sub (by omega)]
        calc
          lc (q^r) * (lc (q^((j-r)-1-k)) * lp ((2:ℤ)-(j-r)+2*k)) =
              (lc (q^r) * lc (q^((j-r)-1-k))) * lp ((2:ℤ)-(j-r)+2*k) := by ac_rfl
          _ = lc (q^r * q^((j-r)-1-k)) * lp ((2:ℤ)-(j-r)+2*k) := by rw [← map_mul]
          _ = lc (q^(r+j-1-(r+k))) * lp ((2:ℤ)-(r+j)+2*(r+k)) := by
                congr 2
                · rw [← pow_add]
                  congr 1; omega
                · omega
      rw [hq, hsplit]
      abel
  rw [hbase, Nat.add_comm j r, powerNumerL_sum]
  rw [hcorr]
  simp only [f, Nat.cast_add]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t : F} {μ : ℕ → F} {J : MvPolynomial ℕ F →ₗ[F] F}

theorem GaussianLaw.all_rows (h : GaussianLaw q t μ J) (ht : t ≠ 0)
    (b : AddMonoidAlgebra F ℤ) (hc : ∀ r, J (initialRow t (b * powerNumerL q r) 1) = 0)
    (f : MvPolynomial ℕ F) (r : ℕ) : J (polynomialRow q t 0 b r f) = 0 := by
  rw [initialRow_eq]
  induction f using pderiv_induction generalizing r with
  | hc c => rw [initialRow_const, initial_linear, hc, mul_zero]
  | ha f g hf hg => rw [initialRow_plus, map_add, hf, hg, add_zero]
  | hm f i hf hd =>
    rw [h.insert ht, hf, hd, mul_zero, mul_zero, add_zero, zero_sub, neg_eq_zero,
      ← Nat.cast_one (R := ℤ), ← Nat.cast_add, mul_assoc b, powerNumerL_times,
      mul_add, initialRow_add, map_add, hf, zero_add]
    split
    · rw [mul_left_comm, initialRow_scale, initial_linear, hf, mul_zero]
    · rw [mul_neg, mul_left_comm b, ← neg_mul, ← map_neg,
        initialRow_scale, initial_linear, hf, mul_zero]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K]

def oneMoment (μ κ : K) : ℕ → K
  | 0 => 1
  | 1 => μ
  | n + 2 => μ * oneMoment μ κ (n + 1) + κ * (n + 1) * oneMoment μ κ n

theorem oneMoment_step (μ κ : K) (n : ℕ) :
    oneMoment μ κ (n + 1) = μ * oneMoment μ κ n + κ * n * oneMoment μ κ (n - 1) := by
  cases n with
  | zero => simp [oneMoment]
  | succ n => simp [oneMoment]

def monGaussian (μ κ : ℕ → K) (d : ℕ →₀ ℕ) : K :=
  d.prod fun j n => oneMoment (μ j) (κ j) n

private theorem monGaussian_prod (μ κ : ℕ → K) (d : ℕ →₀ ℕ) (s : Finset ℕ)
    (hs : d.support ⊆ s) :
    monGaussian μ κ d = ∏ i ∈ s, oneMoment (μ i) (κ i) (d i) := by
  unfold monGaussian
  apply Finsupp.prod_of_support_subset d hs
  intro i hi
  simp [oneMoment]

private theorem monGaussian_shift (μ κ : ℕ → K) (j : ℕ) (d : ℕ →₀ ℕ) :
    monGaussian μ κ (d + Finsupp.single j 1) =
      μ j * monGaussian μ κ d + κ j * d j * monGaussian μ κ (d - Finsupp.single j 1) := by
  classical
  let s : Finset ℕ := insert j (d.support ∪ (d - Finsupp.single j 1).support)
  have hd : d.support ⊆ s := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
  have hplus : (d + Finsupp.single j 1).support ⊆ s := by
    intro i hi
    by_cases hij : i = j
    · simp [s, hij]
    · have hdi : d i ≠ 0 := by
        intro he
        have hi' : d i + (Finsupp.single j 1 : ℕ →₀ ℕ) i ≠ 0 := by
          simpa only [Finsupp.add_apply] using (Finsupp.mem_support_iff.mp hi)
        apply hi'
        simp [hij, he]
      simp [s, hdi]
  have hminus : (d - Finsupp.single j 1).support ⊆ s := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
  rw [monGaussian_prod μ κ _ s hplus, monGaussian_prod μ κ d s hd,
    monGaussian_prod μ κ _ s hminus]
  have hj : j ∈ s := by simp [s]
  rw [Finset.prod_eq_mul_prod_diff_singleton hj, Finset.prod_eq_mul_prod_diff_singleton hj,
    Finset.prod_eq_mul_prod_diff_singleton hj]
  have hrest : (∏ i ∈ s \ {j}, oneMoment (μ i) (κ i) ((d + Finsupp.single j 1 : ℕ →₀ ℕ) i)) =
      ∏ i ∈ s \ {j}, oneMoment (μ i) (κ i) (d i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := by simpa using (Finset.mem_sdiff.mp hi).2
    simp [Finsupp.add_apply, hij]
  have hrest' : (∏ i ∈ s \ {j}, oneMoment (μ i) (κ i) ((d - Finsupp.single j 1 : ℕ →₀ ℕ) i)) =
      ∏ i ∈ s \ {j}, oneMoment (μ i) (κ i) (d i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := by simpa using (Finset.mem_sdiff.mp hi).2
    simp [hij]
  have hjplus : (d + Finsupp.single j 1 : ℕ →₀ ℕ) j = d j + 1 := by simp [Finsupp.add_apply]
  have hjminus : (d - Finsupp.single j 1 : ℕ →₀ ℕ) j = d j - 1 := by simp
  rw [hjplus, hjminus, hrest, hrest']
  rw [oneMoment_step]
  ring

def gaussian (μ κ : ℕ → K) : MvPolynomial ℕ K →ₗ[K] K :=
  Finsupp.lsum K (fun d => LinearMap.toSpanSingleton K K (monGaussian μ κ d))

theorem gaussian_monomial (μ κ : ℕ → K) (d : ℕ →₀ ℕ) (c : K) :
    gaussian μ κ (monomial d c) = c * monGaussian μ κ d := by
  change (Finsupp.single d c).sum (fun i a => a * monGaussian μ κ i) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem gaussian_one (μ κ : ℕ → K) : gaussian μ κ 1 = 1 := by
  change gaussian μ κ (monomial 0 1) = 1
  rw [gaussian_monomial, one_mul]
  simp [monGaussian]

theorem gaussian_X (μ κ : ℕ → K) (j : ℕ) (f : MvPolynomial ℕ K) :
    gaussian μ κ (MvPolynomial.X j * f) = μ j * gaussian μ κ f +
      κ j * gaussian μ κ (MvPolynomial.pderiv j f) := by
  classical
  refine MvPolynomial.induction_on' f ?_ ?_
  · intro d c
    rw [mul_comm, ← pow_one (X j : MvPolynomial ℕ K), ← monomial_add_single, pderiv_monomial]
    simp only [gaussian_monomial]
    rw [monGaussian_shift]
    ring
  · intro p q hp hq
    rw [mul_add, map_add, map_add, hp, hq, map_add, map_add]
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- The unaugmented functional. δ = 0 for C and δ = 1 for B. -/
def initialJ (q t δ : F) := gaussian (gaussMean q t δ) (gaussVar q t)

omit [CharZero F] in
theorem initialJ_law (q δ : F) {t : F} (hr : ∀ i : ℕ, 0 < i → 1-t^i ≠ 0) :
    GaussianLaw q t (gaussMean q t δ) (initialJ q t δ) :=
  ⟨gaussian_one _ _, gaussian_X _ _, hr⟩

theorem initialJ_B {q t s : F} (hs : s^2=q) (ht : t ≠ 0)
    (hr : ∀ i : ℕ, 0 < i → 1-t^i ≠ 0) :
    tupleSolution q t 0 ![t,-1,s,-s] (initialJ q t 1) := by
  have H := initialJ_law q 1 hr
  refine ⟨H.one,fun r _ f => ?_⟩
  change initialJ q t 1 (polynomialRow q t 0 (fourNumerL t (-1) s (-s)) r f) = 0
  rw [fourNumerL_B t s hs]
  exact H.all_rows ht _ (H.const_B ht) f r

theorem initialJ_C {q t u v : F} (hu : u^2=t) (hv : v^2=q*t) (ht : t ≠ 0)
    (hr : ∀ i : ℕ, 0 < i → 1-t^i ≠ 0) :
    tupleSolution q t 0 ![u,-u,v,-v] (initialJ q t 0) := by
  have H := initialJ_law q 0 hr
  refine ⟨H.one,fun r _ f => ?_⟩
  change initialJ q t 0 (polynomialRow q t 0 (fourNumerL u (-u) v (-v)) r f) = 0
  rw [fourNumerL_C u v hu hv]
  exact H.all_rows ht _ (H.const_C ht) f r

theorem boxEigen_at_zero {q t : F} (h : AlgebraicIndependent ℚ ![q,t])
    (i : ColShape) (hi : i ≠ 0) :
    boxEigen q t 0 i.row i.size ≠ 0 := by
  have he := sum_support_ne (boxMon_independent h)
    ((show (diagramCells i.row i.size).Nonempty from ⟨_,i.origin hi⟩).image boxPlus)
  rw [sum_image boxPlus_inj.injOn] at he
  rw [boxEigen_sum, zero_mul, sub_zero]
  exact mul_ne_zero (boxFactor_ne (q := q) (h.ne_zero 0) (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1))) (by simpa only [boxMon_plus] using he)

theorem initial_unique {q t : F} (h : AlgebraicIndependent ℚ ![q,t]) {b : Fin 4 → F}
    {L M : MvPolynomial ℕ F →ₗ[F] F} (hL : tupleSolution q t 0 b L)
    (hM : tupleSolution q t 0 b M) : L = M := by
  classical
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  have ht1 : t ≠ 1 := trans_ne_one (h.transcendental 1)
  obtain ⟨h0,A,B⟩ := monicP_records h
  have hd : ∀ i : ColShape, i ≠ 0 → boxEigen q t (tupleOmega t 0 b) i.row i.size ≠ 0 := by
    simpa [tupleOmega_prod] using boxEigen_at_zero h
  exact (existsUnique_wardD hq ht ht1 0 (b 0) (b 1) (b 2) (b 3) A B h0 hd).unique
    ⟨hL.1, annihilates_operator hq _ _ _ _ hL.2⟩ ⟨hM.1, annihilates_operator hq _ _ _ _ hM.2⟩

end
end BCMacdonald.Ward
