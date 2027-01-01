import Proof.Density

namespace BCMacdonald.Ward
open PowerSeries
noncomputable section

variable {F : Type*} [Field F]

def evenSeries (v : F) (A : ℕ → F) : PowerSeries F :=
  PowerSeries.mk (evenTail v A)

def evenGeom (v : F) : PowerSeries F :=
  evenSeries v (fun k => if k = 0 then 1 else 0)

theorem evenSeries_mul (v : F) (A : ℕ → F) :
    (1 - C v * X^2) * evenSeries v A = PowerSeries.mk A := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [evenSeries, coeff_mk]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    rw [evenTail_step, Nat.add_sub_cancel, add_sub_cancel_right]
  · have h : n/2 = 0 := by omega
    simp [hn, evenTail, h]

theorem evenGeom_mul (v : F) : (1 - C v * X^2) * evenGeom v = 1 := by
  have hA : PowerSeries.mk (fun k : ℕ => if k = 0 then 1 else 0) = (1 : PowerSeries F) := by
    ext n
    cases n <;> simp
  rw [evenGeom, evenSeries_mul, hA]

theorem evenSeries_eq (v : F) (A : ℕ → F) :
    evenSeries v A = evenGeom v * PowerSeries.mk A := by
  calc
    evenSeries v A = 1 * evenSeries v A := by simp
    _ = ((1-C v*X^2)*evenGeom v)*evenSeries v A := by rw [evenGeom_mul, one_mul]
    _ = evenGeom v*((1-C v*X^2)*evenSeries v A) := by ring
    _ = evenGeom v * PowerSeries.mk A := by rw [evenSeries_mul]

theorem evenGeom_constant (v : F) : constantCoeff (evenGeom v) = 1 := by
  simp [evenGeom, evenSeries, constantCoeff_mk, evenTail]

end
end BCMacdonald.Ward

/-! Restore the cancelled factor only after choosing the end at which
to expand. At zero its inverse starts with -z²/q, giving a second
minus sign and a total offset of -4 before the four boundary factors. -/
namespace BCMacdonald.Ward
open PowerSeries Symmetric
noncomputable section

variable {F : Type*} [Field F]

def frontDen (q t : F) : PowerSeries F := evenGeom q * evenGeom t

def backDen (q t T : F) : PowerSeries F :=
  C (T^2/(q*t)) * evenGeom q⁻¹ * evenGeom t⁻¹

theorem front_cancel (q t : F) :
    (1-C q*X^2) * frontDen q t = evenGeom t := by
  rw [frontDen, ← mul_assoc, evenGeom_mul, one_mul]

theorem back_cancel {q : F} (hq : q ≠ 0) (t T : F) :
    (X^2-C q) * backDen q t T = C (-(T^2/t)) * evenGeom t⁻¹ := by
  have H : X^2-C q = C (-q) * (1-C q⁻¹ * X^2) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ hq,
      map_neg, map_neg, map_one]
    ring
  have K : -q * (T^2/(q*t)) = -(T^2/t) := by
    rw [div_mul_eq_div_div, neg_mul, ← mul_div_assoc, mul_div_cancel₀ _ hq]
  rw [H, backDen, ← mul_assoc, mul_mul_mul_comm, evenGeom_mul, mul_one, ← map_mul, K]

theorem infinity_pair (x : ℕ → F) (t : F) (h : AddMonoidAlgebra F ℤ) :
    extractMode h (infinityMode (powerInput x) t) =
      pairing false (evenGeom t * Kernel.series 0 t x) 0 h := by
  have H : infinityMode (powerInput x) t =
      fun k => zcoeff (evenGeom t * Kernel.series 0 t x) (side false k+0) := by
    funext k
    rw [Kernel.series, ← evenSeries_eq]
    cases k with
    | ofNat n =>
      simp only [infinityMode, side, Bool.false_eq_true, if_false, add_zero, Int.ofNat_eq_natCast,
        zcoeff_nat, evenSeries, coeff_mk, powerInput]
    | negSucc n =>
      simp [infinityMode, zcoeff, side]
  rw [H]
  rfl

theorem origin_pair (x : ℕ → F) (t T : F) (h : AddMonoidAlgebra F ℤ) :
    extractMode h (originMode (powerInput x) t T) =
      pairing true (C (-(T^2/t)) * evenGeom t⁻¹ * Kernel.series 0 t⁻¹ x) (-2) h := by
  have H : originMode (powerInput x) t T =
      fun k => zcoeff (C (-(T^2/t)) * evenGeom t⁻¹ * Kernel.series 0 t⁻¹ x) (side true k+ -2) := by
    funext k
    rw [Kernel.series, mul_assoc, ← evenSeries_eq, zcoeff_const]
    cases k with
    | ofNat n =>
      simp only [originMode, side, if_true, zcoeff, Int.ofNat_eq_natCast]
      rw [if_neg (show ¬ 0 ≤ -(n:ℤ) + -2 by omega), mul_zero]
    | negSucc n =>
      cases n with
      | zero => norm_num [originMode, side, zcoeff]
      | succ n =>
        rw [show side true (Int.negSucc (n+1)) + -2 = (n:ℤ) by simp [side]; omega,
          zcoeff_nat, evenSeries, coeff_mk, originMode, neg_mul]
        rfl
  rw [H]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

theorem vertexShift_bound (w u : F) (f : MvPolynomial ℕ F) :
    ∃ N : ℕ, (vertexShift w f).natDegree < N ∧
      ∀ b ∈ range N, (vertexShift u ((vertexShift w f).coeff b)).natDegree < N := by
  let d := (vertexShift w f).natDegree
  let s := (range (d+1)).sup fun b => (vertexShift u ((vertexShift w f).coeff b)).natDegree
  let N := d+s+1
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]
    omega
  · intro b hb
    by_cases hbd : b ≤ d
    · have hmem : b ∈ range (d+1) := by simp; omega
      have hsup := Finset.le_sup (f := fun b => (vertexShift u ((vertexShift w f).coeff b)).natDegree) hmem
      dsimp [N, s] at *
      omega
    · have hzero : (vertexShift w f).coeff b = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        change (vertexShift w f).natDegree < b
        omega
      rw [hzero, map_zero]
      dsimp [N]
      omega

theorem vertexBlock_rect (u v w : F) (f : MvPolynomial ℕ F) (N : ℕ) (c : ℕ → F) :
    vertexBlock u v w (range N ×ˢ range N) (fun r => c r.1) f =
      ∑ b ∈ range N, ∑ a ∈ range N,
        c a • vertexMode u v (a+b) ((vertexShift w f).coeff b) := by
  classical
  unfold vertexBlock
  rw [Finset.sum_product]
  rw [Finset.sum_comm]

end
end BCMacdonald.Ward

/-! A common finite rectangle suffices for both signs of the Laurent
variable. Negative series indices and out-of-range modes both give zero. -/
namespace BCMacdonald.Ward
open Finset PowerSeries
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem zcoeff_vertex (B : PowerSeries F) (v : F) (x : ℕ → F) (b j N : ℕ) (hj : j < N) :
    zcoeff (B * Kernel.series 0 v x) ((j:ℤ)-b) =
      ∑ a ∈ range N, coeff a B * MvPolynomial.eval x (modeFactor v (a+b) j) := by
  by_cases hb : b ≤ j
  · rw [← Int.natCast_sub hb, zcoeff_nat, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hle : range (j-b+1) ⊆ range N := range_mono (by omega)
    symm
    refine (sum_subset hle ?_).symm.trans ?_
    · intro a _ ha
      have h := mt mem_range.mpr ha
      rw [modeFactor, if_neg (by omega), map_zero, mul_zero]
    · refine sum_congr rfl fun a ha => ?_
      have h := mem_range.mp ha
      rw [modeFactor, if_pos (by omega), eval_vertexA, Kernel.series, coeff_mk,
        show j-(a+b) = j-b-a by omega]
  · rw [zcoeff, if_neg (by omega)]
    symm
    refine sum_eq_zero fun a _ => ?_
    rw [modeFactor, if_neg (by omega), map_zero, mul_zero]

omit [CharZero F] in
theorem zcoeff_kernel_zero (B : PowerSeries F) (v : F) (x : ℕ → F) :
    zcoeff (B * Kernel.series 0 v x) 0 = coeff 0 B := by
  simp only [zcoeff, le_refl, if_true, Int.toNat_zero, coeff_zero_eq_constantCoeff_apply,
    map_mul, Kernel.series_constant, mul_one]

theorem vertexBlock_pair_sum (B : PowerSeries F) (w u v : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) {N : ℕ}
    (hg : ∀ b ∈ range N, (vertexShift u ((vertexShift w f).coeff b)).natDegree < N) :
    MvPolynomial.eval x (vertexBlock u v w (range N ×ˢ range N) (fun r => coeff r.1 B) f) =
    ∑ b ∈ range N, ∑ j ∈ range N,
      MvPolynomial.eval x ((vertexShift u ((vertexShift w f).coeff b)).coeff j) *
        zcoeff (B * Kernel.series 0 v x) ((j:ℤ)-b) := by
  rw [vertexBlock_rect u v w f N (fun a => coeff a B), map_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [map_sum]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    vertexMode_range u v _ _ (hg b hb), map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [zcoeff_vertex B v x b j N (mem_range.mp hj), mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem eval_shiftAt_sum (u z : F) (x : ℕ → F) (f : MvPolynomial ℕ F)
    {N : ℕ} (h : (vertexShift u f).natDegree < N) :
    eval x (shiftAt u z f) =
      ∑ j ∈ range N, eval x ((vertexShift u f).coeff j) * z^j := by
  rw [eval_shiftAt, ← eval_vertexShift]
  exact Polynomial.eval₂_eq_sum_range' (eval x) h z

theorem eval_nested_shift (w u y z : F) (x : ℕ → F) (f : MvPolynomial ℕ F)
    {N : ℕ} (h : (vertexShift w f).natDegree < N)
    (hg : ∀ b ∈ range N, (vertexShift u ((vertexShift w f).coeff b)).natDegree < N) :
    eval x (shiftAt u z (shiftAt w y f)) =
      ∑ b ∈ range N, ∑ j ∈ range N,
        eval x ((vertexShift u ((vertexShift w f).coeff b)).coeff j) * z^j * y^b := by
  rw [eval_shiftAt, eval_shiftAt_sum w y (replaceLetter x z u) f h]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← eval_shiftAt]
  rw [eval_shiftAt_sum u z x ((vertexShift w f).coeff b) (hg b hb)]
  rw [Finset.sum_mul]

theorem shiftAt_commute_eval (w u y z : F) (x : ℕ → F) (f : MvPolynomial ℕ F) :
    eval x (shiftAt u z (shiftAt w y f)) =
      eval x (shiftAt w y (shiftAt u z f)) := by
  rw [eval_shiftAt, eval_shiftAt, eval_shiftAt, eval_shiftAt]
  have heq : replaceLetter (replaceLetter x z u) y w =
      replaceLetter (replaceLetter x y w) z u := by
    funext k
    simp [replaceLetter]
    ring
  rw [heq]

end
end BCMacdonald.Ward

/-! Evaluation separates finite Laurent polynomials over an infinite field. -/
namespace BCMacdonald.Ward
open Finset Polynomial
noncomputable section

variable {F : Type*} [Field F] [Infinite F]

theorem laurentHom_zero (h : AddMonoidAlgebra F ℤ)
    (hz : ∀ z (hn : z ≠ 0), laurentHom z hn h = 0) : h = 0 := by
  let s := h.support
  let N := s.sup Int.natAbs
  have hn (k : ℤ) (hk : k ∈ s) : 0 ≤ k+(N:ℤ) := by
    have H : k.natAbs ≤ N := le_sup (f := Int.natAbs) hk
    omega
  let d := fun k : ℤ => (k+(N:ℤ)).toNat
  let f : Polynomial F := ∑ k ∈ s, C (h k) * X^(d k)
  have he : f = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:F)).infinite_compl.mono
    intro z hne
    have hnz : z ≠ 0 := hne
    change f.eval z = Polynomial.eval z 0
    rw [Polynomial.eval_zero, show (0:F) = laurentHom z hnz h * z^N by rw [hz, zero_mul],
      laurentHom_apply, laurentAt, Finsupp.sum, sum_mul]
    unfold f
    rw [Polynomial.eval_finset_sum]
    refine sum_congr rfl fun k hk => ?_
    have hd : (d k : ℤ) = k+N := Int.toNat_of_nonneg (hn k hk)
    rw [eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast z (d k), hd,
      zpow_add₀ hnz, zpow_natCast, mul_assoc]
  ext k
  by_cases hk : k ∈ s
  · have H := congrArg (fun p : Polynomial F => p.coeff (d k)) he
    simp only [f, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at H
    rw [sum_eq_single_of_mem k hk] at H
    · simpa using H
    · intro j hj hjk
      have hne : d k ≠ d j := by
        have h1 := hn k hk
        have h2 := hn j hj
        unfold d
        omega
      rw [if_neg hne, mul_zero]
  · exact Finsupp.notMem_support_iff.mp hk

theorem laurentHom_ext {f g : AddMonoidAlgebra F ℤ}
    (h : ∀ z (hn : z ≠ 0), laurentHom z hn f = laurentHom z hn g) : f = g := by
  apply sub_eq_zero.mp
  apply laurentHom_zero
  intro z hn
  rw [map_sub, h z hn, sub_self]

end
end BCMacdonald.Ward

/-! The two iterated shifts give the same Laurent numerator with
opposite exponent conventions at infinity and at zero. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def nestedNumer (rev : Bool) (w u : F) (x : ℕ → F) (f : MvPolynomial ℕ F) (N : ℕ) :=
  (∑ b ∈ range N, ∑ j ∈ range N, AddMonoidAlgebra.single (side rev ((j:ℤ)-b))
    (eval x ((vertexShift u ((vertexShift w f).coeff b)).coeff j))) - lc (eval x f)

theorem side_side (rev : Bool) (k : ℤ) : side rev (side rev k) = k := by
  cases rev <;> simp [side]

variable [CharZero F]

theorem nested_front (q : F) (x : ℕ → F) (f : MvPolynomial ℕ F) {N : ℕ}
    (h : (vertexShift q f).natDegree < N)
    (hg : ∀ b ∈ range N, (vertexShift q⁻¹ ((vertexShift q f).coeff b)).natDegree < N) :
    shiftDiff q (powerInput x) f = nestedNumer false q q⁻¹ x f N := by
  apply laurentHom_ext
  intro z hz
  rw [eval_difference q z hz x f, map_sub, eval_nested_shift q q⁻¹ z⁻¹ z x f h hg,
    nestedNumer, map_sub, laurentHom_lc]
  simp only [map_sum, laurentHom_single, side, Bool.false_eq_true, if_false,
    zpow_sub₀ hz, zpow_natCast, div_eq_mul_inv, inv_pow, mul_assoc]

theorem nested_back (q : F) (x : ℕ → F) (f : MvPolynomial ℕ F) {N : ℕ}
    (h : (vertexShift q⁻¹ f).natDegree < N)
    (hg : ∀ b ∈ range N, (vertexShift q ((vertexShift q⁻¹ f).coeff b)).natDegree < N) :
    shiftDiff q (powerInput x) f = nestedNumer true q⁻¹ q x f N := by
  apply laurentHom_ext
  intro z hz
  rw [eval_difference q z hz x f, map_sub, shiftAt_commute_eval,
    eval_nested_shift q⁻¹ q z z⁻¹ x f h hg, nestedNumer, map_sub, laurentHom_lc]
  simp only [map_sum, laurentHom_single, side, if_true, neg_sub,
    zpow_sub₀ hz, zpow_natCast, div_eq_mul_inv, inv_pow]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

theorem pairing_nested (rev : Bool) (B : PowerSeries F) (w u v : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) {N : ℕ}
    (hg : ∀ b ∈ range N, (vertexShift u ((vertexShift w f).coeff b)).natDegree < N) :
    pairing rev (B * Kernel.series 0 v x) 0 (nestedNumer rev w u x f N) =
      eval x (vertexBlock u v w (range N ×ˢ range N) (fun r => PowerSeries.coeff r.1 B) f -
        PowerSeries.coeff 0 B • f) := by
  rw [map_sub, vertexBlock_pair_sum B w u v x f hg, smul_eq_C_mul, map_mul, eval_C]
  simp only [nestedNumer, map_sub, map_sum, pairing_single, side_side, add_zero, pairing_lc,
    zcoeff_kernel_zero]
  rw [mul_comm (eval x f)]

end
end BCMacdonald.Ward

/-! The two nonnegative mode expansions for the operator of (4).
The origin series uses the polynomial with reversed coefficients. -/
namespace BCMacdonald.Ward
open Finset PowerSeries
noncomputable section

variable {F : Type*} [Field F]

def frontSeries (q t a b c d : F) := frontNumer a b c d * frontDen q t
def backSeries (q t T a b c d : F) := backNumer a b c d * backDen q t T
def boundaryOmega (t T a b c d : F) := T^2*(a*b*c*d)/t^2

theorem front_constant (q t a b c d : F) :
    coeff 0 (frontSeries q t a b c d) = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply, frontSeries, frontNumer, frontDen, evenGeom_constant]

theorem back_constant {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (T a b c d : F) :
    coeff 0 (backSeries q t T a b c d) = t * boundaryOmega t T a b c d / q := by
  simp [coeff_zero_eq_constantCoeff_apply, backSeries, backNumer, backDen, evenGeom_constant]
  unfold boundaryOmega
  field_simp

theorem front_extract {q : F} (hq : q ≠ 0) (t a b c d : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) :
    extractMode (fourNumerL a b c d * differenceNumer hq (powerInput x) f)
        (infinityMode (powerInput x) t) =
      pairing false (frontSeries q t a b c d * Kernel.series 0 t x) 0
        (shiftDiff q (powerInput x) f) := by
  rw [infinity_pair, ← differenceNumer_spec hq (powerInput x) f, frontSeries, mul_assoc,
    ← pairing_front, mul_left_comm (fourNumerL a b c d) (poleFactor q), pairing_pole_front,
    ← mul_assoc, front_cancel]

theorem back_extract {q : F} (hq : q ≠ 0) (t T a b c d : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) :
    extractMode (fourNumerL a b c d * differenceNumer hq (powerInput x) f)
        (originMode (powerInput x) t T) =
      pairing true (backSeries q t T a b c d * Kernel.series 0 t⁻¹ x) 0
        (shiftDiff q (powerInput x) f) := by
  rw [origin_pair, ← differenceNumer_spec hq (powerInput x) f, backSeries,
    mul_assoc (backNumer a b c d), ← pairing_back, mul_left_comm (fourNumerL a b c d) (poleFactor q),
    pairing_pole_back, ← mul_assoc (X^2-C q), back_cancel hq]

variable [CharZero F]

theorem infinity_block {q : F} (hq : q ≠ 0) (t a b c d : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) {N : ℕ}
    (h : (vertexShift q f).natDegree < N)
    (hg : ∀ b ∈ range N, (vertexShift q⁻¹ ((vertexShift q f).coeff b)).natDegree < N) :
    extractMode (fourNumerL a b c d * differenceNumer hq (powerInput x) f)
        (infinityMode (powerInput x) t) =
      MvPolynomial.eval x (vertexBlock q⁻¹ t q (range N ×ˢ range N)
        (fun r => coeff r.1 (frontSeries q t a b c d)) f - f) := by
  rw [front_extract hq, nested_front q x f h hg,
    pairing_nested false (frontSeries q t a b c d) q q⁻¹ t x f hg, front_constant, one_smul]

theorem origin_block {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (T a b c d : F) (x : ℕ → F)
    (f : MvPolynomial ℕ F) {N : ℕ}
    (h : (vertexShift q⁻¹ f).natDegree < N)
    (hg : ∀ b ∈ range N, (vertexShift q ((vertexShift q⁻¹ f).coeff b)).natDegree < N) :
    extractMode (fourNumerL a b c d * differenceNumer hq (powerInput x) f)
        (originMode (powerInput x) t T) =
      MvPolynomial.eval x (vertexBlock q t⁻¹ q⁻¹ (range N ×ˢ range N)
        (fun r => coeff r.1 (backSeries q t T a b c d)) f - (t*boundaryOmega t T a b c d/q) • f) := by
  rw [back_extract hq, nested_back q x f h hg,
    pairing_nested true (backSeries q t T a b c d) q⁻¹ q t⁻¹ x f hg, back_constant hq ht]

end
end BCMacdonald.Ward

/-! Lift a joint polynomial on a restricted parameter set and arbitrary
power sums to a polynomial family of vectors on the whole space. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F σ : Type*} [Field F]

def jointEval (A : Set (σ → F)) :
    MvPolynomial (σ ⊕ ℕ) F →ₐ[F] ((A × (ℕ → F)) → F) :=
  aeval fun k z => Sum.elim z.1.val z.2 k

theorem jointEval_eq (A : Set (σ → F)) (w : MvPolynomial (σ ⊕ ℕ) F)
    (x : A) (y : ℕ → F) :
    jointEval A w (x,y) = eval (Sum.elim x.val y) w := by
  induction w using MvPolynomial.induction_on with
  | C a => rw [jointEval, aeval_C, eval_C]; rfl
  | add a b ha hb => rw [map_add, Pi.add_apply, ha, hb, map_add]
  | mul_X a i ha => rw [map_mul, Pi.mul_apply, ha, map_mul, eval_X, jointEval, aeval_X]

theorem joint_mem (A : Set (σ → F)) (k : σ) :
    (fun z : A × (ℕ → F) => z.1.val k) ∈ (jointEval A).range :=
  ⟨X (Sum.inl k), by change jointEval A (X (Sum.inl k)) = _; rw [jointEval, aeval_X]; rfl⟩

theorem powers_joint_mem (A : Set (σ → F)) (k : ℕ) :
    (fun z : A × (ℕ → F) => powerInput z.2 k) ∈ (jointEval A).range := by
  cases k with
  | zero => exact (jointEval A).range.zero_mem
  | succ k => exact ⟨X (Sum.inr k), by change jointEval A (X (Sum.inr k)) = _; rw [jointEval, aeval_X]; rfl⟩

theorem polyOn_of_joint [Infinite F] (A : Set (σ → F))
    (f : (σ → F) → MvPolynomial ℕ F)
    (hf : (fun z : A × (ℕ → F) => eval z.2 (f z.1.val)) ∈ (jointEval A).range) :
    PolyOn A f := by
  obtain ⟨w, hw⟩ := hf
  let g := fun x : σ → F => aeval (Sum.elim (fun i => C (x i)) X) w
  have he (x : σ → F) (y : ℕ → F) : eval y (g x) = eval (Sum.elim x y) w := by
    unfold g
    clear hw
    induction w using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | mul_X a i ha =>
      rw [map_mul, map_mul, ha, aeval_X, map_mul, eval_X]
      cases i <;> simp
  refine ⟨g, PolyComb.of_joint w g he, fun x hx => MvPolynomial.funext fun y => ?_⟩
  exact (he x y).trans ((jointEval_eq A w ⟨x,hx⟩ y).symm.trans (congrFun hw (⟨x,hx⟩,y)))

end
end BCMacdonald.Ward

/-! A fixed finite set of possible Laurent powers suffices for the
cancelled difference, simultaneously at all power sum inputs. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I : Type*} [Field F]

theorem FiniteModes.support_bound {S : Subalgebra F (I → F)}
    {f : I → AddMonoidAlgebra F ℤ} (hf : FiniteModes S f) :
    ∃ s : Finset ℤ, ∀ i, (f i).support ⊆ s := by
  induction hf with
  | term k hu =>
    refine ⟨{k}, fun i => ?_⟩
    simp only [lc_mul_lp]
    exact Finsupp.support_single_subset
  | add _ _ h g =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨r, hr⟩ := g
    refine ⟨s ∪ r, fun i => ?_⟩
    exact Finsupp.support_add.trans (union_subset_union (hs i) (hr i))

theorem finiteModes_difference {q : F} (hq : q ≠ 0) (f : MvPolynomial ℕ F)
    {S : Subalgebra F (I → F)} {p : I → ℕ → F} (hp : ∀ k, (fun i => p i k) ∈ S) :
    FiniteModes S (fun i => differenceNumer hq (p i) f) := by
  unfold differenceNumer
  generalize (shiftDiff_rows hq f).choose = l
  induction l with
  | nil => exact .const S 0
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, rowPart]
    exact ((FiniteModes.const S _).mul (finiteModes_deleted hp u.2)).add ih

theorem difference_support {q : F} (hq : q ≠ 0) (b : AddMonoidAlgebra F ℤ)
    (f : MvPolynomial ℕ F) :
    ∃ s : Finset ℤ, ∀ x : ℕ → F, (b * differenceNumer hq (powerInput x) f).support ⊆ s := by
  have H := finiteModes_difference hq f (S := ⊤) (p := powerInput) (fun _ => by simp)
  exact ((FiniteModes.const _ b).mul H).support_bound

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

def levelCurve {F : Type*} [Field F] (t : F) : Bool → F :=
  fun b => if b then t⁻¹ else t

theorem levelCurve_coord {F : Type*} [Field F] {q t : F}
    (hq : q ≠ 0) (ht : t ≠ 0) (i : Bool) :
    CurveCoord (insert t (Set.range (fun n : ℕ => q^(n+1))))
      (fun z => levelCurve z i) := by
  cases i
  · simpa [levelCurve] using
      (curve_poly (s := insert t (Set.range (fun n : ℕ => q^(n+1)))) (X : Polynomial F))
  · change CurveCoord (insert t (Set.range (fun n : ℕ => q^(n+1))))
      (fun z => z⁻¹)
    have hnonzero : ∀ z ∈ insert t (Set.range (fun n : ℕ => q^(n+1))),
        (X : Polynomial F).eval z ≠ 0 := by
      intro z hz
      rcases hz with rfl | ⟨n, rfl⟩
      · simpa using ht
      · simpa using (pow_ne_zero (n+1) hq)
    simpa only [eval_X] using
      (curve_inv (s := insert t (Set.range (fun n : ℕ => q^(n+1)))) X hnonzero)

theorem level_ne_one {F : Type*} [Field F] {q : F}
    (hq : Function.Injective (fun n : ℕ => q^n)) (n : ℕ) : q^(n+1) ≠ 1 := by
  intro h
  have he : n+1 = 0 := hq (by simpa using h : q^(n+1) = q^0)
  omega

end
end BCMacdonald.Ward

/-! Lift the seven coordinates (t,t⁻¹,T,b₀,b₁,b₂,b₃) jointly.
The operator and all tests are polynomial on the admissible graph. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

abbrev LevelIndex := Bool ⊕ Option (Fin 4)

variable {F : Type*} [Field F]

def levelDomain (F : Type*) [Field F] : Set (LevelIndex → F) :=
  {x | x (.inl false) ≠ 0 ∧ x (.inl false) ≠ 1 ∧ x (.inl true) = (x (.inl false))⁻¹}

def levelPoint (t : F) (z : Option (Fin 4) → F) : LevelIndex → F :=
  Sum.elim (levelCurve t) z

theorem levelPoint_mem {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) (z : Option (Fin 4) → F) :
    levelPoint t z ∈ levelDomain F := ⟨ht, h1, rfl⟩

def lettersFour (b : Fin 4 → F) := fourNumerL (b 0) (b 1) (b 2) (b 3)

def levelNumer (x : LevelIndex → F) := lettersFour (fun i => x (.inr (some i)))

theorem levelNumer_finite :
    FiniteModes (jointEval (levelDomain F)).range
      (fun z : (levelDomain F) × (ℕ → F) => levelNumer z.1.val) :=
  finiteModes_four (joint_mem (levelDomain F) (.inr (some 0))) (joint_mem (levelDomain F) (.inr (some 1)))
    (joint_mem (levelDomain F) (.inr (some 2))) (joint_mem (levelDomain F) (.inr (some 3)))

variable [CharZero F]

omit [CharZero F] in
theorem level_inverse_mem :
    (fun z : (levelDomain F) × (ℕ → F) => (z.1.val (.inl false))⁻¹) ∈
      (jointEval (levelDomain F)).range := by
  have e : (fun z : (levelDomain F) × (ℕ → F) => (z.1.val (.inl false))⁻¹) =
      (fun z : (levelDomain F) × (ℕ → F) => z.1.val (.inl true)) :=
    _root_.funext fun z => z.1.property.2.2.symm
  rw [e]
  exact joint_mem (levelDomain F) (.inl true)

theorem level_mode_mem
    {g : (levelDomain F) × (ℕ → F) → AddMonoidAlgebra F ℤ}
    (hg : FiniteModes (jointEval (levelDomain F)).range g)
    : (fun z : (levelDomain F) × (ℕ → F) => modeMap (powerInput z.2) (z.1.val (.inl false))
        (z.1.val (.inr none)) (g z)) ∈ (jointEval (levelDomain F)).range :=
  family_variableMap (I := (levelDomain F) × (ℕ → F))
    (S := (jointEval (levelDomain F)).range) (p := fun z => powerInput z.2)
    (t := fun z => z.1.val (.inl false)) (T := fun z => z.1.val (.inr none))
    (f := g) (powers_joint_mem (levelDomain F)) (joint_mem (levelDomain F) (.inl false))
    level_inverse_mem (fun z => z.1.property.1) (fun z => z.1.property.2.1)
    (joint_mem (levelDomain F) (.inr none)) hg

theorem level_poly {f : (LevelIndex → F) → MvPolynomial ℕ F}
    {g : (levelDomain F) × (ℕ → F) → AddMonoidAlgebra F ℤ}
    (hg : FiniteModes (jointEval (levelDomain F)).range g)
    (he : ∀ x : levelDomain F, ∀ y, eval y (f x.val) =
      modeMap (powerInput y) (x.val (.inl false)) (x.val (.inr none)) (g (x,y))) :
    PolyOn (levelDomain F) f := by
  apply polyOn_of_joint
  have ee : (fun z : (levelDomain F) × (ℕ → F) => eval z.2 (f z.1.val)) =
      (fun z => modeMap (powerInput z.2) (z.1.val (.inl false)) (z.1.val (.inr none)) (g z)) := by
    funext z
    rcases z with ⟨x,y⟩
    exact he x y
  exact ee.symm ▸ level_mode_mem hg

def levelOp {q : F} (hq : q ≠ 0) (x : LevelIndex → F) :=
  wardOperator hq (x (.inl false)) (x (.inr none)) (levelNumer x)

def levelTest (q : F) (r : ℕ) (f : MvPolynomial ℕ F) (x : LevelIndex → F) :=
  polynomialRow q (x (.inl false)) (x (.inr none)) (levelNumer x) r f

theorem levelOp_poly {q : F} (hq : q ≠ 0) (f : MvPolynomial ℕ F) :
    PolyOn (levelDomain F) (fun x => levelOp hq x f) := by
  apply level_poly (levelNumer_finite.mul (finiteModes_difference hq f
    (p := fun z => powerInput z.2) (powers_joint_mem (levelDomain F))))
  intro x y
  exact eval_wardOperator hq _ _ _ f y

theorem levelTest_poly (q : F) (r : ℕ) (f : MvPolynomial ℕ F) :
    PolyOn (levelDomain F) (levelTest q r f) := by
  apply level_poly ((levelNumer_finite.mul (.const _ (powerNumerL q r))).mul
    (finiteModes_deleted (p := fun z => powerInput z.2) (powers_joint_mem (levelDomain F)) f))
  intro x y
  exact eval_polynomialRow q _ _ _ r f y

end
end BCMacdonald.Ward

/-! The precise finite sample obligation, with independent positive
lengths for all four numerator strings. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def levelSamples (q : F) (c : Fin 4 → F) : Set (LevelIndex → F) :=
  {x | ∃ (m : ℕ) (z : Option (Fin 4) → F), z ∈ Set.pi Set.univ (stringSets q (q^(m+1)) c) ∧
    x = levelPoint (q^(m+1)) z}

theorem levelSamples_dense {q t : F} (hq : q ≠ 0) (ht : t ≠ 0)
    (hp : Function.Injective (fun n : ℕ => q^n)) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (z : Option (Fin 4) → F) :
    DenseAt (levelSamples q c) (levelPoint t z) :=
  dense_strings_levels (S := levelSamples q c) hp c hc levelCurve (levelCurve_coord hq ht)
    (fun n y hy => ⟨n,y,hy,rfl⟩) z

theorem levelSamples_subset {q : F} (hq : q ≠ 0)
    (hp : Function.Injective (fun n : ℕ => q^n)) (c : Fin 4 → F) :
    levelSamples q c ⊆ levelDomain F := by
  rintro _ ⟨m,z,_,rfl⟩
  exact levelPoint_mem (pow_ne_zero _ hq) (level_ne_one hp m) z

def StringSamples (q : F) (c : Fin 4 → F) : Prop :=
  ∀ (m n : ℕ) (k : Fin 4 → ℕ), 0 < m → 0 < n → (∀ i, 0 < k i) →
    ∃ L : MvPolynomial ℕ F →ₗ[F] F, L 1 ≠ 0 ∧
      ∀ r : ℕ, 0 < r → ∀ g, L (polynomialRow q (q^m) ((q^m)^n)
        (lettersFour (fun i => c i * q^(k i))) r g) = 0

variable [CharZero F]

theorem StringSamples.on_levels {q : F} {c : Fin 4 → F} (h : StringSamples q c)
    (hq : q ≠ 0) {x : LevelIndex → F} (hx : x ∈ levelSamples q c) :
    ∃ L : MvPolynomial ℕ F →ₗ[F] F, L 1 ≠ 0 ∧
      (∀ r : ℕ, 0 < r → ∀ g, L (levelTest q r g x) = 0) ∧ ∀ g, L (levelOp hq x g) = 0 := by
  obtain ⟨m,z,hz,rfl⟩ := hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (q^(m+1))^(n+1) = z none := hz none (Set.mem_univ _)
  have hk (i : Fin 4) : ∃ k : ℕ, c i * q^(k+1) = z (some i) := hz (some i) (Set.mem_univ _)
  choose k he using hk
  obtain ⟨L, hl, hr⟩ := h (m+1) (n+1) (fun i => k i + 1)
    (Nat.succ_pos _) (Nat.succ_pos _) (fun _ => Nat.succ_pos _)
  simp only [hn, he] at hr
  exact ⟨L, hl, hr, annihilates_operator hq _ _ _ L hr⟩

end
end BCMacdonald.Ward

/-! Recover intrinsic weight bounds in the fixed target basis.
The scaling letter may be any element of infinite multiplicative order. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F]

def weightSpace (P : Module.Basis I F (MvPolynomial ℕ F)) (wt : I → ℕ) (n : ℕ) :=
  Submodule.span F (P '' {i | wt i ≤ n})

def dilate (a : F) : MvPolynomial ℕ F →ₐ[F] MvPolynomial ℕ F :=
  aeval fun i => C (a^(i+1)) * X i

theorem eval_dilate (a : F) (x : ℕ → F) (f : MvPolynomial ℕ F) :
    eval x (dilate a f) = eval (fun k => a^(k+1)*x k) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dilate]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, map_mul, eval_X]; simp [dilate]

theorem HasWeight.dilate_eq [Infinite F] {f : MvPolynomial ℕ F} {n : ℕ}
    (h : HasWeight f n) (a : F) : dilate a f = a^n • f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_dilate, h, smul_eq_C_mul, map_mul, eval_C]

theorem HasWeight.product {f g : MvPolynomial ℕ F} {m n : ℕ}
    (hf : HasWeight f m) (hg : HasWeight g n) : HasWeight (f*g) (m+n) := by
  intro x a
  rw [map_mul, hf, hg, pow_add, map_mul]
  ring

theorem HasWeight.mem_weightSpace [Infinite F] {P : Module.Basis I F (MvPolynomial ℕ F)}
    {wt : I → ℕ} (hw : ∀ i, HasWeight (P i) (wt i)) {a : F}
    (ha : Function.Injective (fun n : ℕ => a^n))
    {f : MvPolynomial ℕ F} {n m : ℕ} (hf : HasWeight f n) (hle : n ≤ m) :
    f ∈ weightSpace P wt m := by
  classical
  apply (P.mem_span_image).mpr
  intro j hj
  have hn := Finsupp.mem_support_iff.mp hj
  have he : (P.coord j).comp (dilate a).toLinearMap = a^(wt j) • P.coord j := by
    apply P.ext
    intro i
    change P.coord j (dilate a (P i)) = a^(wt j) • P.coord j (P i)
    rw [(hw i).dilate_eq, map_smul]
    by_cases h : i = j
    · rw [h]
    · simp [Module.Basis.coord_apply, P.repr_self, h]
  have hh := DFunLike.congr_fun he f
  change P.coord j (dilate a f) = a^(wt j) • P.coord j f at hh
  rw [hf.dilate_eq, map_smul, smul_eq_mul, smul_eq_mul] at hh
  have hn' : P.coord j f ≠ 0 := hn
  have hnj : n = wt j := ha (mul_right_cancel₀ hn' hh)
  exact hnj.ge.trans hle

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

theorem vertexA_weight {F : Type*} [Field F] [CharZero F] (v : F) (n : ℕ) :
    HasWeight (vertexA v n) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro x a
      by_cases hn : n = 0
      · subst n
        rw [vertexA_zero]
        simp
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hbase := congrArg (eval x) (vertexA_newton v n)
        have hscaled := congrArg (eval (fun k => a^(k+1)*x k)) (vertexA_newton v n)
        simp only [eval_mul, eval_C, eval_sum] at hbase hscaled
        have hsum : (∑ i ∈ range n, eval (fun k => a^(k+1)*x k) (vertexA v i) *
              eval (fun k => a^(k+1)*x k) (C (1-v^(n-i)) * X (n-i-1))) =
            a^n * ∑ i ∈ range n, eval x (vertexA v i) *
              eval x (C (1-v^(n-i)) * X (n-i-1)) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [ih i (mem_range.mp hi) x a]
          simp only [eval_mul, eval_C, eval_X]
          have hii := mem_range.mp hi
          have he : i + (n-i-1+1) = n := by omega
          have hp : a^i * a^(n-i-1+1) = a^n := by
            rw [← pow_add, he]
          calc
            a^i * eval x (vertexA v i) * ((1-v^(n-i)) * (a^(n-i-1+1) * x (n-i-1))) =
                a^i * a^(n-i-1+1) * (eval x (vertexA v i) * ((1-v^(n-i))*x (n-i-1))) := by ring
            _ = a^n * (eval x (vertexA v i) * ((1-v^(n-i))*x (n-i-1))) := by rw [hp]
        simp only [eval_mul, eval_C, eval_X] at hsum hscaled hbase
        rw [hsum] at hscaled
        have hbase' : (n:F) * eval x (vertexA v n) =
            ∑ i ∈ range n, eval x (vertexA v i) *
              ((1-v^(n-i)) * x (n-i-1)) := hbase
        rw [← hbase'] at hscaled
        have hcast : (n:F) ≠ 0 := Nat.cast_ne_zero.mpr hn
        apply (mul_left_cancel₀ hcast)
        calc
          (n:F) * eval (fun k => a^(k+1)*x k) (vertexA v n) = a^n * ((n:F) * eval x (vertexA v n)) := hscaled
          _ = (n:F) * (a^n * eval x (vertexA v n)) := by ring

theorem vertexA_dilate {F : Type*} [Field F] [CharZero F] (v a : F) (n : ℕ) :
    dilate a (vertexA v n) = C (a^n) * vertexA v n := by
  haveI : Infinite F := CharZero.infinite F
  simpa only [smul_eq_C_mul] using (vertexA_weight v n).dilate_eq a

end
end BCMacdonald.Ward
