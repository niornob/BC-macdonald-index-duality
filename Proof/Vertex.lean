import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Degree.Support
import Proof.WardOperator

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F σ : Type*} [Field F]

def asFunction (σ F : Type*) [Field F] : MvPolynomial σ F →ₐ[F] ((σ → F) → F) :=
  aeval (fun j x => x j)

theorem asFunction_eval (f : MvPolynomial σ F) (x : σ → F) :
    asFunction σ F f x = eval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [asFunction, aeval_C, eval_C]; rfl
  | add f g hf hg => rw [map_add, Pi.add_apply, hf, hg, map_add]
  | mul_X f j hf =>
    rw [map_mul, Pi.mul_apply, hf, map_mul, eval_X, asFunction, aeval_X]

theorem eval_mem_range (f : MvPolynomial σ F) :
    (fun x => eval x f) ∈ (asFunction σ F).range :=
  ⟨f, _root_.funext fun x => asFunction_eval f x⟩

theorem poly_wardRow (p : ℕ → MvPolynomial σ F) (q t : F)
    (T a b c d : MvPolynomial σ F) (r : ℕ) (f : MvPolynomial ℕ F) :
    ∃ w : MvPolynomial σ F, ∀ x : σ → F, eval x w =
      wardRow (fun j => eval x (p j)) q t (eval x T)
        (fourNumerL (eval x a) (eval x b) (eval x c) (eval x d)) r f := by
  obtain ⟨w, hw⟩ := family_wardRow (p := fun x j => eval x (p j))
    (fun k => eval_mem_range (p k)) (eval_mem_range T)
    (finiteModes_four (eval_mem_range a) (eval_mem_range b) (eval_mem_range c) (eval_mem_range d))
    q t r f
  exact ⟨w, fun x => (asFunction_eval w x).symm.trans (congrFun hw x)⟩

end
end BCMacdonald.Ward

/-! Polynomial rows and the linear endomorphism of the power-sum ring.
The variables X k are p_(k+1). We set the unused p_0 slot to zero. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q : F}

def powerInput (x : ℕ → F) : ℕ → F
  | 0 => 0
  | k+1 => x k

theorem powerInput_mem (F : Type*) [Field F] (k : ℕ) :
    (fun x => powerInput x k) ∈ (asFunction ℕ F).range := by
  cases k with
  | zero => exact (asFunction ℕ F).range.zero_mem
  | succ k => simpa only [eval_X] using eval_mem_range (X k : MvPolynomial ℕ F)

def polynomialRow (q t T : F) (b : AddMonoidAlgebra F ℤ) (r : ℕ) (f : MvPolynomial ℕ F) :=
  (family_wardRow (p := powerInput) (powerInput_mem F) (family_const _ T)
    (.const _ b) q t r f).choose

theorem eval_polynomialRow (q t T : F) (b : AddMonoidAlgebra F ℤ) (r : ℕ)
    (f : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (polynomialRow q t T b r f) = wardRow (powerInput x) q t T b r f := by
  rw [← asFunction_eval]
  exact congrFun (family_wardRow (p := powerInput) (powerInput_mem F) (family_const _ T)
    (.const _ b) q t r f).choose_spec x

variable [Infinite F]

def wardOperator (hq : q ≠ 0) (t T : F) (b : AddMonoidAlgebra F ℤ) :
    MvPolynomial ℕ F →ₗ[F] MvPolynomial ℕ F := by
  let H := fun f => family_wardD (p := powerInput) (powerInput_mem F)
    (family_const _ T) (.const _ b) hq t f
  let D := fun f => (H f).choose
  have he (f : MvPolynomial ℕ F) (x : ℕ → F) :
      eval x (D f) = wardD hq (powerInput x) t T b f :=
    (asFunction_eval _ _).symm.trans (congrFun (H f).choose_spec x)
  refine { toFun := D, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply MvPolynomial.funext
    intro x
    rw [he, wardD_add, map_add, he, he]
  · intro c f
    apply MvPolynomial.funext
    intro x
    simp only [RingHom.id_apply, smul_eq_C_mul, he, wardD_scale, map_mul, eval_C]

theorem eval_wardOperator (hq : q ≠ 0) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (f : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (wardOperator hq t T b f) = wardD hq (powerInput x) t T b f := by
  rw [← asFunction_eval]
  exact congrFun (family_wardD (p := powerInput) (powerInput_mem F) (family_const _ T)
    (.const _ b) hq t f).choose_spec x

theorem wardOperator_rows (hq : q ≠ 0) (f : MvPolynomial ℕ F) :
    ∃ l : List (ℕ × MvPolynomial ℕ F), ∀ t T b,
      wardOperator hq t T b f = (l.map fun u => polynomialRow q t T b (u.1+1) u.2).sum := by
  obtain ⟨l,hl⟩ := wardD_rows hq f
  refine ⟨l, fun t T b => MvPolynomial.funext (fun x => ?_)⟩
  rw [eval_wardOperator, hl]
  clear hl
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add,
      eval_polynomialRow, ih]

theorem annihilates_operator (hq : q ≠ 0) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (M : MvPolynomial ℕ F →ₗ[F] F)
    (h : ∀ r : ℕ, 0 < r → ∀ g, M (polynomialRow q t T b r g) = 0)
    (f : MvPolynomial ℕ F) : M (wardOperator hq t T b f) = 0 := by
  obtain ⟨l,hl⟩ := wardOperator_rows hq f
  rw [hl]
  clear hl
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, map_add, h _ (Nat.succ_pos _) _, ih, add_zero]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

theorem correctedMode_unique (p : ℕ → F) {t : F} (ht : t ≠ 0) (T : F)
    (u : ℤ → F) (h0 : u 0 = 1-T) (hm1 : u (-1) = 0)
    (hu : ∀ k : ℤ, u (k+2)-t*u k = (1-t)*spectrum p t T (k+2)) :
    u = correctedMode p t T := by
  have hpos : ∀ k : ℕ, u (k:ℤ) = correctedMode p t T k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa [correctedMode_zero] using h0
    | one =>
      have a := hu (-1)
      have b := correctedMode_step p ht T (-1)
      rw [show (-1:ℤ)+2=1 by decide, hm1] at a
      rw [show (-1:ℤ)+2=1 by decide, correctedMode_neg_one] at b
      linear_combination a-b
    | more k ih0 ih1 =>
      have a := hu (k:ℤ)
      have b := correctedMode_step p ht T (k:ℤ)
      rw [show (↑(k+2):ℤ) = (k:ℤ)+2 by norm_num] at ⊢
      linear_combination a-b+t*ih0
  have hneg : ∀ k : ℕ, u (-(k:ℤ)) = correctedMode p t T (-(k:ℤ)) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa [correctedMode_zero] using h0
    | one => simpa [correctedMode_neg_one] using hm1
    | more k ih0 ih1 =>
      have a := hu (-((k+2:ℕ):ℤ))
      have b := correctedMode_step p ht T (-((k+2:ℕ):ℤ))
      have hc : u (-(k:ℤ)) = correctedMode p t T (-(k:ℤ)) := ih0
      rw [show -((k+2:ℕ):ℤ)+2 = -(k:ℤ) by omega] at a b
      rw [hc] at a
      rw [← b] at a
      have he : t * (u (-((k+2:ℕ):ℤ)) - correctedMode p t T (-((k+2:ℕ):ℤ))) = 0 := by
        have hh : t * u (-((k+2:ℕ):ℤ)) =
            t * correctedMode p t T (-((k+2:ℕ):ℤ)) := by
          calc
            _ = correctedMode p t T (-↑k) -
                (correctedMode p t T (-↑k) - t * u (-((k+2:ℕ):ℤ))) := by ring
            _ = correctedMode p t T (-↑k) -
                (correctedMode p t T (-↑k) - t * correctedMode p t T (-((k+2:ℕ):ℤ))) := by rw [a]
            _ = _ := by ring
        rw [mul_sub, hh, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht)
  funext z
  cases z with
  | ofNat k => simpa using hpos k
  | negSucc k =>
      convert hneg (k+1) using 1

theorem correctedMode_one (p : ℕ → F) {t : F} (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) :
    correctedMode p t T 1 = (1-t)*p 1 := by
  have h := correctedMode_step p ht T (-1)
  rw [show (-1:ℤ)+2=1 by decide, correctedMode_neg_one] at h
  simp only [spectrum] at h
  rw [positiveW_one p (sub_ne_zero.mpr (Ne.symm ht1))] at h
  simpa [mul_zero] using h

theorem correctedMode_neg_two (p : ℕ → F) {t : F} (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) :
    correctedMode p t T (-2) = (T^2-T)/t := by
  have h := correctedMode_step p ht T (-2)
  rw [show (-2:ℤ)+2=0 by decide, correctedMode_zero] at h
  simp only [spectrum] at h
  field_simp [sub_ne_zero.mpr (Ne.symm ht1)] at h
  have hh : t * correctedMode p t T (-2) = T^2-T := by
    calc
      _ = (1-T)-(1-T-t*correctedMode p t T (-2)) := by ring
      _ = (1-T)-(1-T^2) := by rw [h]
      _ = _ := by ring
  apply (eq_div_iff ht).2
  simpa [mul_comm] using hh

theorem correctedMode_neg_three (p : ℕ → F) {t : F} (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) :
    correctedMode p t T (-3) = (T^2/t)*(1-t⁻¹)*p 1 := by
  have h := correctedMode_step p ht T (-3)
  rw [show (-3:ℤ)+2=-1 by decide, correctedMode_neg_one] at h
  rw [zero_sub] at h
  change -(t * correctedMode p t T (-3)) =
    (1-t) * (T^2/t * positiveW p t⁻¹ 1) at h
  have htinv : t⁻¹ ≠ 1 := by
    intro h
    apply ht1
    calc t = (t⁻¹)⁻¹ := by simp
      _ = 1 := by rw [h, inv_one]
  rw [positiveW_one p (sub_ne_zero.mpr (Ne.symm htinv))] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr ht)
  rw [neg_mul, h]
  field_simp
  ring

end
end BCMacdonald.Ward

/-! The exponential factor of V(z) in Lemma 2, coefficient by
coefficient. The input variable X i stands for p_(i+1). -/
namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {F : Type*} [Field F]

def vertexA (v : F) (n : ℕ) : MvPolynomial ℕ F :=
  if n = 0 then 1 else C (n : F)⁻¹ *
    ∑ i ∈ range n, if _h : i < n then
      vertexA v i * (C (1-v^(n-i)) * X (n-i-1)) else 0
termination_by n

theorem vertexA_zero (v : F) : vertexA v 0 = 1 := by
  rw [vertexA, if_pos rfl]

variable [CharZero F]

theorem vertexA_newton (v : F) (n : ℕ) :
    C (n : F) * vertexA v n =
      ∑ i ∈ range n, vertexA v i * (C (1-v^(n-i)) * X (n-i-1)) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [vertexA, if_neg hn, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    map_one, one_mul]
  exact sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)

theorem eval_vertexA (v : F) (x : ℕ → F) (n : ℕ) :
    eval x (vertexA v n) = dualRow 0 v x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, vertexA_zero, map_one, dualRow_base]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := F) |>.mpr hn)
    have h := congrArg (eval x) (vertexA_newton v n)
    rw [map_mul, eval_C, map_sum] at h
    rw [h, dualRow_newton]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [map_mul, ih i hi', map_mul, eval_C, eval_X, Shifts.scale,
      zero_pow (Nat.sub_pos_of_lt hi').ne', sub_zero, div_one]

end
end BCMacdonald.Ward

/-! Plethystic substitution X-z+uz as an ordinary polynomial in z,
with coefficients in the power-sum ring. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def vertexShift (u : F) : MvPolynomial ℕ F →+* Polynomial (MvPolynomial ℕ F) :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.C (X i) + Polynomial.C (C (u^(i+1)-1)) * Polynomial.X^(i+1)

theorem vertexShift_C (u c : F) :
    vertexShift u (C c) = Polynomial.C (C c) := by
  rw [vertexShift, eval₂Hom_C, RingHom.comp_apply]

theorem vertexShift_X (u : F) (i : ℕ) :
    vertexShift u (X i) = Polynomial.C (X i) +
      Polynomial.C (C (u^(i+1)-1)) * Polynomial.X^(i+1) := by
  rw [vertexShift, eval₂Hom_X']

theorem vertexShift_coeff_mul_X (u : F) (f : MvPolynomial ℕ F) (i n : ℕ) :
    (vertexShift u (f * X i)).coeff n = (vertexShift u f).coeff n * X i +
      if i+1 ≤ n then (vertexShift u f).coeff (n-(i+1)) * C (u^(i+1)-1) else 0 := by
  rw [map_mul, vertexShift_X, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]

theorem vertexShift_deriv (u : F) (f : MvPolynomial ℕ F) (n : ℕ) :
    pderiv 0 ((vertexShift u f).coeff n) = (vertexShift u (pderiv 0 f)).coeff n := by
  induction f using MvPolynomial.induction_on generalizing n with
  | C a =>
    simp only [vertexShift_C, Polynomial.coeff_C, pderiv_C, map_zero, Polynomial.coeff_zero]
    split <;> simp
  | add f g hf hg =>
    rw [map_add, Polynomial.coeff_add, map_add, hf, hg, map_add, map_add,
      Polynomial.coeff_add]
  | mul_X f i hf =>
    rw [vertexShift_coeff_mul_X, map_add, pderiv_mul, hf, pderiv_mul (f := f) (g := X i),
      map_add, Polynomial.coeff_add, vertexShift_coeff_mul_X]
    by_cases h : i = 0
    · subst i
      rw [pderiv_X_self, mul_one, mul_one]
      split <;> simp only [pderiv_mul, hf, pderiv_C, mul_zero, add_zero, map_zero]
      ring
    · rw [pderiv_X_of_ne h, mul_zero, mul_zero, map_zero, Polynomial.coeff_zero]
      split <;> simp only [pderiv_mul, hf, pderiv_C, mul_zero, add_zero, map_zero]

end
end BCMacdonald.Ward

/-! Differentiating the exponential coefficients in p₁. The summand
where the derivative hits p₁ itself is the endpoint i=n. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem pderiv_vertexA (v : F) (n : ℕ) :
    pderiv 0 (vertexA v (n+1)) = C (1-v) * vertexA v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H := congrArg (pderiv 0) (vertexA_newton v (n+1))
    rw [pderiv_C_mul, map_sum] at H
    simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, sum_add_distrib] at H
    have H₁ : (∑ i ∈ range (n+1), pderiv 0 (vertexA v i) *
        (C (1-v^(n+1-i)) * X (n+1-i-1))) = C (1-v) * (C (n:F) * vertexA v n) := by
      rw [sum_range_succ', vertexA_zero, pderiv_one, zero_mul, add_zero,
        vertexA_newton, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (mem_range.mp hi), Nat.succ_sub_succ_eq_sub, mul_assoc]
    have H₂ : (∑ i ∈ range (n+1), vertexA v i *
        (C (1-v^(n+1-i)) * pderiv 0 (X (n+1-i-1)))) = vertexA v n * C (1-v) := by
      rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
      · simp
      · intro i hi hin
        have h := mem_range.mp hi
        rw [pderiv_X_of_ne (by omega), mul_zero, mul_zero]
    rw [H₁,H₂] at H
    have hn : (C ((n+1:ℕ):F) : MvPolynomial ℕ F) ≠ 0 :=
      C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    apply mul_left_cancel₀ hn
    rw [H, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

end
end BCMacdonald.Ward

/-! Nonnegative modes of the type A vertex. Only the finite support
of the shifted polynomial contributes to each coefficient. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def modeFactor (v : F) (k j : ℕ) : MvPolynomial ℕ F :=
  if k ≤ j then vertexA v (j-k) else 0

def vertexMode (u v : F) (k : ℕ) (f : MvPolynomial ℕ F) :=
  (vertexShift u f).sum fun j c => modeFactor v k j * c

theorem vertexMode_range (u v : F) (k : ℕ) (f : MvPolynomial ℕ F) {n : ℕ}
    (hn : (vertexShift u f).natDegree < n) :
    vertexMode u v k f =
      ∑ j ∈ range n, modeFactor v k j * (vertexShift u f).coeff j :=
  Polynomial.sum_over_range' _ (fun _ => mul_zero _) n hn

theorem vertexMode_add (u v : F) (k : ℕ) (f g : MvPolynomial ℕ F) :
    vertexMode u v k (f+g) = vertexMode u v k f + vertexMode u v k g := by
  rw [vertexMode, map_add]
  exact Polynomial.sum_add_index _ _ _ (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem vertexMode_scale (u v : F) (k : ℕ) (c : F) (f : MvPolynomial ℕ F) :
    vertexMode u v k (C c * f) = C c * vertexMode u v k f := by
  let n := (vertexShift u (C c * f)).natDegree + (vertexShift u f).natDegree + 1
  rw [vertexMode_range u v k _ (n := n) (by unfold n; omega),
    vertexMode_range u v k f (n := n) (by unfold n; omega), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, vertexShift_C, Polynomial.coeff_C_mul, mul_left_comm]

def vertexLinear (u v : F) (k : ℕ) : Module.End F (MvPolynomial ℕ F) where
  toFun := vertexMode u v k
  map_add' := vertexMode_add u v k
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, vertexMode_scale]

variable [CharZero F]

theorem modeFactor_deriv (v : F) (k j : ℕ) :
    pderiv 0 (modeFactor v k j) = C (1-v) * modeFactor v (k+1) j := by
  by_cases h : k+1 ≤ j
  · rw [modeFactor, if_pos (by omega), modeFactor, if_pos h,
      show j-k = j-(k+1)+1 by omega, pderiv_vertexA]
  rw [modeFactor, modeFactor, if_neg h, mul_zero]
  split
  · rw [show j-k = 0 by omega, vertexA_zero, pderiv_one]
  · exact map_zero _

theorem vertex_commutator (u v : F) (k : ℕ) (f : MvPolynomial ℕ F) :
    pderiv 0 (vertexMode u v k f) - vertexMode u v k (pderiv 0 f) =
      C (1-v) * vertexMode u v (k+1) f := by
  let n := (vertexShift u f).natDegree + (vertexShift u (pderiv 0 f)).natDegree + 1
  have hf : (vertexShift u f).natDegree < n := by unfold n; omega
  have hg : (vertexShift u (pderiv 0 f)).natDegree < n := by unfold n; omega
  rw [vertexMode_range u v k f hf, vertexMode_range u v k _ hg,
    vertexMode_range u v (k+1) f hf, map_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pderiv_mul, modeFactor_deriv, vertexShift_deriv, add_sub_cancel_right, mul_assoc]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def replaceLetter (p : ℕ → F) (z u : F) (j : ℕ) :=
  p j + (u^(j+1)-1)*z^(j+1)

theorem eval_vertexShift (u : F) (p : ℕ → F) (z : F) (f : MvPolynomial ℕ F) :
    Polynomial.eval₂ (eval p) z (vertexShift u f) = eval (replaceLetter p z u) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [vertexShift_C, Polynomial.eval₂_C, eval_C, eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval₂_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval₂_mul, hf, vertexShift_X, Polynomial.eval₂_add,
      Polynomial.eval₂_C, eval_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      eval_C, Polynomial.eval₂_X_pow, map_mul, eval_X, replaceLetter]

theorem vertexShift_coeff_zero (u : F) (f : MvPolynomial ℕ F) :
    (vertexShift u f).coeff 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [vertexShift_C]
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f i hf => rw [vertexShift_coeff_mul_X, hf, if_neg (by omega), add_zero]

theorem eval_vertexMode_zero (u v : F) (p : ℕ → F) (f : MvPolynomial ℕ F) :
    eval p (vertexMode u v 0 f) =
      ∑ j ∈ range ((vertexShift u f).natDegree+1),
        eval p (vertexA v j) * eval p ((vertexShift u f).coeff j) := by
  rw [vertexMode_range u v 0 f (Nat.lt_succ_self _), map_sum]
  simp only [modeFactor, zero_le, if_true, Nat.sub_zero, map_mul]

theorem replaceLetter_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → F)
    {i : ι} (hi : i ∈ s) (u : F) :
    replaceLetter (fun k => ∑ j ∈ s, a j^(k+1)) (a i) u =
      fun k => ∑ j ∈ s, (Function.update a i (u*a i) j)^(k+1) := by
  funext k
  rw [replaceLetter, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi,
    Function.update_self, mul_pow]
  have h : (∑ j ∈ s.erase i, (Function.update a i (u*a i) j)^(k+1)) =
      ∑ j ∈ s.erase i, a j^(k+1) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open PowerSeries Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def scaledE (p : ℕ → F) (t : F) : PowerSeries F :=
  PowerSeries.mk (fun d => t^d * signedE p d)

omit [CharZero F] in
theorem scaledE_constant (p : ℕ → F) (t : F) :
    constantCoeff (scaledE p t) = 1 := by
  rw [scaledE, constantCoeff_mk]
  simp [signedE]

theorem scaledE_euler (p : ℕ → F) (t : F) :
    Kernel.euler (scaledE p t) =
      scaledE p t * Kernel.driver 0 0 (fun k => -(t^(k+1)*p (k+1))) := by
  apply PowerSeries.ext
  intro N
  cases N with
  | zero => simp [scaledE, Kernel.euler, Kernel.driver]
  | succ n =>
    rw [Kernel.coeff_euler, Kernel.coeff_driver_mul]
    have hsum :
        (∑ i ∈ range (n+1), coeff i (scaledE p t) *
          (Shifts.scale 0 0 (n+1-i) *
            (-(t^(n+1-i-1+1)*p (n+1-i-1+1))))) =
        -t^(n+1) * (∑ i ∈ range (n+1), signedE p i * p (n+1-i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hii : i ≤ n := by simpa using mem_range.mp hi
      have hpow : i + (n+1-i) = n+1 := by omega
      have hidx : n+1-i-1+1 = n+1-i := by omega
      have hscale : Shifts.scale (0:F) (0:F) (n+1-i) = 1 := by
        unfold Shifts.scale
        have hpos : 0 < n+1-i := by omega
        rw [zero_pow hpos.ne']
        norm_num
      simp only [scaledE, coeff_mk, hscale, one_mul]
      calc
        _ = -(t^i*t^(n+1-i))*(signedE p i*p (n+1-i)) := by rw [hidx]; ring
        _ = _ := by rw [← pow_add, hpow]
    rw [hsum]
    have hE : (n+1:F) * signedE p (n+1) =
        -(∑ i ∈ range (n+1), signedE p i * p (n+1-i)) := by
      rw [signedE]
      have hn : n+1 ≠ 0 := by omega
      simp only [if_neg hn]
      have hs : (∑ i ∈ range (n+1),
          if _h : i < n+1 then signedE p i * p (n+1-i) else 0) =
          ∑ i ∈ range (n+1), signedE p i * p (n+1-i) := by
        apply sum_congr rfl
        intro i hi
        simp [mem_range.mp hi]
      rw [hs]
      field_simp [Nat.cast_ne_zero.mpr hn]
      rw [Nat.cast_succ]
      ring
    rw [scaledE, coeff_mk]
    rw [Nat.cast_succ, mul_left_comm, hE, mul_neg, neg_mul]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open PowerSeries Finset
noncomputable section

variable {F : Type*} [Field F]

def ratioCoeff (p : ℕ → F) (t : F) (d : ℕ) :=
  if d = 0 then 1 else (1-t)*positiveW p t d

theorem ratio_convolution (p : ℕ → F) {t : F} (ht : t ≠ 1) (d : ℕ) :
    (∑ j ∈ range (d+1), signedE p j * ratioCoeff p t (d-j)) =
      t^d * signedE p d := by
  have he : signedE p 0 = 1 := by rw [signedE, if_pos rfl]
  cases d with
  | zero => simp [ratioCoeff]
  | succ k =>
    have h : (∑ j ∈ range k, signedE p (j+1) * ratioCoeff p t (k+1-(j+1))) =
        (1-t) * ∑ j ∈ range k, if _h : 0 < j+1 ∧ j+1 < k+1 then
          signedE p (j+1) * positiveW p t (k+1-(j+1)) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [dif_pos (by omega), ratioCoeff, if_neg (by omega), mul_left_comm]
    rw [sum_range_succ, sum_range_succ', h, Nat.sub_zero, he, one_mul, Nat.sub_self]
    rw [show ratioCoeff p t 0 = 1 by rw [ratioCoeff, if_pos rfl], mul_one,
      ratioCoeff, if_neg (Nat.succ_ne_zero k), positiveW, sum_range_succ']
    simp only [lt_self_iff_false, false_and, dite_false, add_zero]
    rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr ht.symm)]
    ring

end
end BCMacdonald.Ward

/-! The two constructions of the coefficient at infinity agree. The
same theorem at t⁻¹ gives the expansion at zero without its T² factor. -/
namespace BCMacdonald.Ward
open PowerSeries Finset
noncomputable section

variable {F : Type*} [Field F]

theorem scaledE_mul_ratio (p : ℕ → F) {v : F} (hv : v ≠ 1) :
    scaledE p 1 * PowerSeries.mk (ratioCoeff p v) = scaledE p v := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [scaledE, coeff_mk, one_pow, one_mul] using ratio_convolution p hv n

theorem scaledE_driver (p : ℕ → F) (v : F) :
    Kernel.driver 0 0 (fun k => -((1:F)^(k+1) * p (k+1))) +
      Kernel.driver 0 v (fun k => p (k+1)) =
    Kernel.driver 0 0 (fun k => -(v^(k+1) * p (k+1))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [Kernel.driver]
  | succ n =>
    simp [Kernel.driver, Shifts.scale]
    ring

variable [CharZero F]

theorem scaledE_mul_kernel (p : ℕ → F) (v : F) :
    scaledE p 1 * Kernel.series 0 v (fun k => p (k+1)) = scaledE p v := by
  rw [Kernel.unique 0 0 _ (scaledE p v) (scaledE_constant _ _) (scaledE_euler _ _)]
  apply Kernel.unique
  · rw [map_mul, scaledE_constant, Kernel.series_constant, one_mul]
  · rw [Kernel.euler_mul, scaledE_euler, Kernel.euler_series, ← scaledE_driver p v]
    ring

theorem ratio_kernel (p : ℕ → F) {v : F} (hv : v ≠ 1) :
    PowerSeries.mk (ratioCoeff p v) = Kernel.series 0 v (fun k => p (k+1)) := by
  have hn : scaledE p 1 ≠ 0 := by
    intro h
    have H := scaledE_constant p 1
    rw [h, map_zero] at H
    exact zero_ne_one H
  exact mul_left_cancel₀ hn ((scaledE_mul_ratio p hv).trans (scaledE_mul_kernel p v).symm)

theorem vertexA_ratio (p : ℕ → F) {v : F} (hv : v ≠ 1) (j : ℕ) :
    MvPolynomial.eval (fun k => p (k+1)) (vertexA v j) = ratioCoeff p v j := by
  rw [eval_vertexA]
  have h := congrArg (coeff j) (ratio_kernel p hv)
  rw [Kernel.series, coeff_mk, coeff_mk] at h
  exact h.symm

end
end BCMacdonald.Ward

/-! The finite-letter formula for V_0 preceding (8) of the moments
note. No diagonalization or type A branching claim is used here. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [DecidableEq ι]

def ordinaryPowers (s : Finset ι) (a : ι → F) (j : ℕ) := ∑ i ∈ s, a i^(j+1)

theorem vertexA_finite (s : Finset ι) (a : ι → F) (hinj : Set.InjOn a s)
    (ha : ∀ i ∈ s, a i ≠ 0) {v : F} (hv : v ≠ 1) (j : ℕ) :
    eval (ordinaryPowers s a) (vertexA v j) =
      (if j = 0 then v^s.card else 0) + (1-v) * ∑ i ∈ s, a i ^ j * weight s a v i := by
  rw [show ordinaryPowers s a = (fun k => (fun r => ∑ i ∈ s, a i^r) (k+1)) from rfl,
    vertexA_ratio (fun r => ∑ i ∈ s, a i^r) hv j, ratioCoeff]
  by_cases hj : j = 0
  · simp only [hj, if_true, pow_zero, one_mul, moment_zero s a v hinj ha]
    ring
  · rw [if_neg hj, if_neg hj, zero_add, positiveW_eq s a v hinj hv _ (Nat.pos_of_ne_zero hj)]

theorem vertexMode_zero_finite (s : Finset ι) (a : ι → F) (hinj : Set.InjOn a s)
    (ha : ∀ i ∈ s, a i ≠ 0) (u : F) {v : F} (hv : v ≠ 1) (f : MvPolynomial ℕ F) :
    eval (ordinaryPowers s a) (vertexMode u v 0 f) =
      v^s.card * eval (ordinaryPowers s a) f + (1-v) *
        ∑ i ∈ s, weight s a v i * eval (ordinaryPowers s (Function.update a i (u*a i))) f := by
  rw [eval_vertexMode_zero]
  simp only [vertexA_finite s a hinj ha hv, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · rw [if_pos rfl, vertexShift_coeff_zero]
    · intro j _ hj
      rw [if_neg hj, zero_mul]
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : ordinaryPowers s (Function.update a i (u*a i)) =
      replaceLetter (ordinaryPowers s a) (a i) u := (replaceLetter_sum s a hi u).symm
  rw [hi', ← eval_vertexShift, Polynomial.eval₂_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

end
end BCMacdonald.Ward

/-! Vanishing on arbitrarily large simple alphabets extends to
alphabets with arbitrary scalar multiplicities. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem eval_line_zero (f : MvPolynomial ℕ F) (w : ℕ → Polynomial F)
    {s : Set F} (hs : s.Infinite)
    (h : ∀ a ∈ s, eval (fun j => (w j).eval a) f = 0) (a : F) :
    eval (fun j => (w j).eval a) f = 0 := by
  let g := eval₂Hom Polynomial.C w
  have he (z : F) (p : MvPolynomial ℕ F) :
      (g p).eval z = eval (fun j => (w j).eval z) p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [show g (C c) = _ from eval₂Hom_C Polynomial.C w c, Polynomial.eval_C, eval_C]
    | add f k hf hk => rw [map_add, Polynomial.eval_add, hf, hk, map_add]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.eval_mul, hf, show g (X i) = _ from eval₂Hom_X' Polynomial.C w i,
        map_mul, eval_X]
  have hg : g f = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono (by
    intro x hx
    change (g f).eval x = Polynomial.eval x 0
    rw [he, h x hx, Polynomial.eval_zero]))
  rw [← he, hg, Polynomial.eval_zero]

def VanishAfter (N : ℕ) (f : MvPolynomial ℕ F) (x : ℕ → F) : Prop :=
  ∀ s : Finset F, N ≤ s.card → (∀ i ∈ s, i ≠ 0) →
    eval (fun k => ordinaryPowers s id k + x k) f = 0

variable [CharZero F] {N : ℕ} {f : MvPolynomial ℕ F} {x : ℕ → F}

theorem VanishAfter.letter (h : VanishAfter N f x) (z : F) :
    VanishAfter N f (fun k => x k + z^(k+1)) := by
  classical
  intro s hs hn
  let w := fun k => Polynomial.C (ordinaryPowers s id k + x k) + Polynomial.X^(k+1)
  have he (a : F) (k : ℕ) : (w k).eval a =
      ordinaryPowers s id k + (x k + a^(k+1)) := by
    simp [w, add_assoc]
  simp_rw [← he]
  apply eval_line_zero f w (insert (0:F) s).finite_toSet.infinite_compl
  intro a ha
  have hh : a ≠ 0 ∧ a ∉ s := by simpa using ha
  have hl : N ≤ (insert a s).card := by rw [card_insert_of_notMem hh.2]; omega
  have hz : ∀ i ∈ insert a s, i ≠ 0 := by
    simpa only [forall_mem_insert] using And.intro hh.1 hn
  have e : (fun k => (w k).eval a) = fun k => ordinaryPowers (insert a s) id k + x k := by
    funext k
    rw [he, ordinaryPowers, ordinaryPowers, sum_insert hh.2, id_eq]
    ring
  rw [e]
  exact h _ hl hz

theorem VanishAfter.weight (h : VanishAfter N f x) (z c : F) :
    VanishAfter N f (fun k => x k + c*z^(k+1)) := by
  have hi (n : ℕ) : VanishAfter N f (fun k => x k + (n:F)*z^(k+1)) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using ih.letter z
  intro s hs hn
  let w := fun k => Polynomial.C (ordinaryPowers s id k + x k) +
    Polynomial.X * Polynomial.C (z^(k+1))
  have he (a : F) (k : ℕ) : (w k).eval a =
      ordinaryPowers s id k + (x k + a*z^(k+1)) := by
    simp [w, add_assoc]
  simp_rw [← he]
  apply eval_line_zero f w (Set.infinite_range_of_injective (Nat.cast_injective (R := F)))
  rintro _ ⟨n,rfl⟩
  simp_rw [he]
  exact hi n s hs hn

theorem VanishAfter.sum (h : VanishAfter N f x) (r : Finset F) (c : F → F) :
    VanishAfter N f (fun k => x k + ∑ z ∈ r, c z * z^(k+1)) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using h
  | @insert a r ha ih =>
    simp_rw [sum_insert ha, add_comm (c a * _), ← add_assoc]
    exact ih.weight _ _

end
end BCMacdonald.Ward

/-! Separation by large ordinary alphabets, without a fixed degree
bound. Finite interpolation supplies exactly the power sums in f.vars. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

theorem basis_power_delta [DecidableEq F] (s : Finset F) {j : ℕ} (hj : j < s.card) (k : ℕ) :
    (∑ z ∈ s, z^j * (Lagrange.basis s id z).coeff k) = if k = j then 1 else 0 := by
  have hd : (Polynomial.X ^ j : Polynomial F).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hj
  have he := Lagrange.eq_interpolate (v := id) (s := s) Function.injective_id.injOn hd
  rw [Lagrange.interpolate_apply] at he
  have hc := congrArg (fun p : Polynomial F => p.coeff k) he
  simpa only [Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X, id_eq] using hc.symm

theorem weighted_letters (s : Finset F) (hn : ∀ z ∈ s, z ≠ 0) (r : Finset ℕ)
    (hr : ∀ j ∈ r, j < s.card) (x : ℕ → F) :
    ∃ c : F → F, ∀ j ∈ r, (∑ z ∈ s, c z * z^(j+1)) = x j := by
  classical
  refine ⟨fun z => (∑ k ∈ r, (Lagrange.basis s id z).coeff k * x k) / z, fun j hj => ?_⟩
  calc
    _ = ∑ z ∈ s, ∑ k ∈ r, z^j * (Lagrange.basis s id z).coeff k * x k := by
      refine sum_congr rfl fun z hz => ?_
      rw [pow_succ, mul_comm (z^j), ← mul_assoc, div_mul_cancel₀ _ (hn z hz), sum_mul]
      exact sum_congr rfl fun k _ => by ring
    _ = x j := by
      rw [sum_comm]
      simp_rw [← sum_mul, basis_power_delta s (hr j hj)]
      simp [ite_mul, hj]

variable [CharZero F]

theorem ordinary_dense {N : ℕ} {f : MvPolynomial ℕ F} (h : VanishAfter N f 0) :
    f = 0 := by
  classical
  obtain ⟨s,hs,hc⟩ := (Set.finite_singleton (0:F)).infinite_compl.exists_subset_card_eq
    (N + f.vars.sup id + 1)
  have hn : ∀ z ∈ s, z ≠ 0 := fun z hz => hs hz
  have hr : ∀ j ∈ f.vars, j < s.card := by
    intro j hj
    have hu : j ≤ f.vars.sup id := le_sup (f := id) hj
    omega
  apply MvPolynomial.funext
  intro x
  obtain ⟨c,hc'⟩ := weighted_letters s hn f.vars hr (fun k => x k - ordinaryPowers s id k)
  have hz := h.sum s c s (by omega) hn
  rw [map_zero, ← hz]
  apply hom_congr_vars _ _ rfl
  · ext a
    simp
  · intro j hj _
    simp only [eval_X, hc' j hj, Pi.zero_apply, zero_add]
    ring

theorem ordinary_ext {f g : MvPolynomial ℕ F} (N : ℕ)
    (h : ∀ s : Finset F, N ≤ s.card → (∀ z ∈ s, z ≠ 0) →
      eval (ordinaryPowers s id) f = eval (ordinaryPowers s id) g) : f = g := by
  apply sub_eq_zero.mp
  apply ordinary_dense (N := N)
  intro s hs hn
  simpa only [Pi.zero_apply, add_zero, map_sub, sub_eq_zero] using h s hs hn

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I M : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]

def boxSlice (F : Type*) [Field F] [Module F M] (P : I → M) (wt : I → ℕ)
    (i : I) (k : ℕ) : Submodule F M :=
  Submodule.span F (P '' {j | j ≤ i ∧ wt j + k = wt i})

def Deletes (P : I → M) (wt : I → ℕ) (k : ℕ) (D : Module.End F M) : Prop :=
  ∀ i, D (P i) ∈ boxSlice F P wt i k

variable {P : I → M} {wt : I → ℕ} {D E : Module.End F M} {k r : ℕ}

theorem boxSlice_self (F : Type*) [Field F] [Module F M] (P : I → M)
    (wt : I → ℕ) (i : I) : P i ∈ boxSlice F P wt i 0 :=
  Submodule.subset_span ⟨i, ⟨le_rfl, Nat.add_zero _⟩, rfl⟩

theorem boxSlice_trans {i j : I} (hji : j ≤ i) (hw : wt j + k = wt i) :
    boxSlice F P wt j r ≤ boxSlice F P wt i (k+r) := by
  apply Submodule.span_mono
  rintro _ ⟨l, ⟨hl, hw'⟩, rfl⟩
  exact ⟨l, ⟨hl.trans hji, by omega⟩, rfl⟩

theorem Deletes.map_slice (hD : Deletes P wt r D) (i : I) {x : M}
    (hx : x ∈ boxSlice F P wt i k) : D x ∈ boxSlice F P wt i (k+r) := by
  suffices boxSlice F P wt i k ≤ (boxSlice F P wt i (k+r)).comap D from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j, ⟨hj, hw⟩, rfl⟩
  exact boxSlice_trans hj hw (hD j)

theorem Deletes.diagonal {a : I → F} (hD : ∀ i, D (P i) = a i • P i) (wt : I → ℕ) :
    Deletes P wt 0 D := by
  intro i
  rw [hD]
  exact Submodule.smul_mem _ _ (boxSlice_self F P wt i)

theorem Deletes.commutator {A : Module.End F M} {c : F}
    (hD : Deletes P wt 1 D) (hE : Deletes P wt k E)
    (hc : c ≠ 0) (h : ∀ x, D (E x) - E (D x) = c • A x) :
    Deletes P wt (k+1) A := by
  intro i
  have h₁ := hD.map_slice i (hE i)
  have h₂ := hE.map_slice i (hD i)
  rw [add_comm 1] at h₂
  have he := (boxSlice F P wt i (k+1)).sub_mem h₁ h₂
  rw [h] at he
  simpa only [inv_smul_smul₀ hc] using
    (boxSlice F P wt i (k+1)).smul_mem c⁻¹ he

theorem vertex_deletes [CharZero F] (P : I → MvPolynomial ℕ F) (wt : I → ℕ)
    (u v : F) (hv : v ≠ 1) (a : I → F)
    (h₀ : ∀ i, vertexMode u v 0 (P i) = a i • P i)
    (h₁ : ∀ i, pderiv 0 (P i) ∈ boxSlice F P wt i 1) (k : ℕ) :
    Deletes P wt k (vertexLinear u v k) := by
  induction k with
  | zero => exact Deletes.diagonal (D := vertexLinear u v 0) h₀ wt
  | succ k ih =>
    let D : Module.End F (MvPolynomial ℕ F) := (pderiv 0).toLinearMap
    have hD : Deletes P wt 1 D := h₁
    apply hD.commutator ih (sub_ne_zero.mpr hv.symm)
    intro x
    rw [smul_eq_C_mul]
    exact vertex_commutator u v k x

end
end BCMacdonald.Ward
