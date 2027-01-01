import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Monotone.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Proof.Rows

namespace BCMacdonald
open Polynomial
noncomputable section

/-- Boxes in the first member of each row pair, including incomplete pairs. -/
abbrev Boxes (lam : ℕ → ℕ) (r : ℕ) := (i : Fin r) × Fin (lam (2 * i.val))

theorem card_boxes (lam : ℕ → ℕ) (r : ℕ) :
    Fintype.card (Boxes lam r) = topCount lam r := by
  simp only [Boxes, Fintype.card_sigma, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => lam (2 * i)) r

variable {K ι : Type*} [Field K] [Fintype ι]

/-- For the paper's numerator, the weight at (i,j) is q^j t^(-2i). -/
def factors (w : ι → K) : K[X] := ∏ i, (1 - C (w i) * X)

theorem factors_degree (w : ι → K) : (factors w).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le Finset.univ (fun i => 1 - C (w i) * X)).trans ?_
  calc
    _ ≤ ∑ _i : ι, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (natDegree_sub_le ..).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    _ = _ := by simp

theorem factors_root (w : ι → K) (i : ι) (nz : w i ≠ 0) :
    (factors w).eval (w i)⁻¹ = 0 := by
  rw [factors, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [mul_inv_cancel₀ nz]

/-- No assumption that the moment or its constant coefficient is nonzero.
The extra interpolation point is zero, even when the shape is empty. -/
theorem determined (p : K[X]) (w : ι → K) (inj : Function.Injective w)
    (nz : ∀ i, w i ≠ 0) (zeros : ∀ i, p.eval (w i)⁻¹ = 0)
    (bd : p.natDegree ≤ Fintype.card ι) :
    p = C (p.eval 0) * factors w := by
  let g : Option ι → K := fun i => Option.elim i 0 (fun j => (w j)⁻¹)
  have gi : Function.Injective g := by
    intro i j
    cases i <;> cases j <;> simp [g, nz, inj.eq_iff, eq_comm (a := (0 : K))]
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ gi
  · intro i
    cases i with
    | none => simp [g, factors, eval_prod]
    | some i =>
      change p.eval (w i)⁻¹ = (C (p.eval 0) * factors w).eval (w i)⁻¹
      rw [zeros, eval_mul, factors_root w i (nz i), mul_zero]
  · rw [Fintype.card_option]
    exact Nat.lt_succ_of_le (max_le bd ((natDegree_C_mul_le _ _).trans (factors_degree w)))

variable {lam : ℕ → ℕ} {r : ℕ}

end
end BCMacdonald

namespace BCMacdonald
noncomputable section

variable {K : Type*} [Field K] {q t : K} {lam : ℕ → ℕ} {r : ℕ}

/-- Only multiplicative independence is needed for separation of the roots. -/
structure Parameters (q t : K) : Prop where
  q_ne : q ≠ 0
  t_ne : t ≠ 0
  separate : ∀ {i j k l : ℕ}, q^i * t^j = q^k * t^l → i = k ∧ j = l

namespace Parameters
variable (h : Parameters q t)
include h

end Parameters
end
end BCMacdonald

/-! A concrete field for Sections 3–6. The two polynomial variables
represent the formal square roots of q and t. -/
namespace BCMacdonald.Generic
open Polynomial
noncomputable section

abbrev R := ℚ[X][X]
abbrev K := FractionRing R
abbrev embed : R →+* K := algebraMap R K
def sqrtQ : K := embed (C X)
def sqrtT : K := embed X
def q := sqrtQ ^ 2
def t := sqrtT ^ 2

theorem embed_injective : Function.Injective embed := IsFractionRing.injective R K

theorem sqrt_parameters : Parameters sqrtQ sqrtT := by
  constructor
  · intro e
    have := embed_injective (show embed (C X) = embed 0 by rw [map_zero]; exact e)
    simp at this
  · intro e
    have := embed_injective (show embed X = embed 0 by rw [map_zero]; exact e)
    simp at this
  · intro i j k l e
    unfold sqrtQ sqrtT at e
    simp only [← map_pow, ← map_mul] at e
    have eq := embed_injective e
    have row := congrArg natDegree eq
    rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero _ X_ne_zero),
      natDegree_C_mul_X_pow _ _ (pow_ne_zero _ X_ne_zero)] at row
    subst l
    have col := C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) eq)
    exact ⟨by simpa using congrArg natDegree col, rfl⟩

theorem parameters : Parameters q t := by
  refine ⟨pow_ne_zero _ sqrt_parameters.q_ne, pow_ne_zero _ sqrt_parameters.t_ne, ?_⟩
  intro i j k l e
  simp only [q, t, ← pow_mul] at e
  obtain ⟨a,b⟩ := sqrt_parameters.separate e
  omega

end
end BCMacdonald.Generic

namespace BCMacdonald
noncomputable section

variable {K : Type*} [Field K]

theorem Parameters.one_sub_pow {q t : K} (h : Parameters q t) {r : ℕ} (hr : 0 < r) :
    1 - t^r ≠ 0 := by
  intro e
  have eq := h.separate (i := 0) (j := 0) (k := 0) (l := r)
    (by simpa using sub_eq_zero.mp e)
  omega

namespace Shifts
def scale (q t : K) (r : ℕ) := (1 - q^r) / (1 - t^r)

end Shifts
end
end BCMacdonald

namespace BCMacdonald.Grid
open Finset
noncomputable section

variable {K : Type*} [Field K] {q t : K}

theorem factor_eq_iff (p : Parameters q t) (u v w z i j : ℕ) :
    1 - (q^u*t^v/(q^w*t^z)) * q^j * (t⁻¹)^i = 0 ↔
      u+j = w ∧ v = z+i := by
  rw [sub_eq_zero, eq_comm, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i p.t_ne),
    one_mul, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero w p.q_ne)
      (pow_ne_zero z p.t_ne))]
  rw [show q^u*t^v*q^j = q^(u+j)*t^v by rw [pow_add]; ring,
    show t^i*(q^w*t^z) = q^w*t^(z+i) by rw [pow_add]; ring]
  exact ⟨fun h => p.separate h, fun ⟨a,b⟩ => by rw [a,b]⟩

/-- D at the target, with no restriction on the existence of the pole box. -/
def poleValue (q t : K) (k l d : ℕ) := q * t^(2*k) / (q^l * t^d)

end
end BCMacdonald.Grid

namespace BCMacdonald.Pole

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

abbrev Frac (K : Type*) [Field K] := FractionRing K[X]

abbrev incl : K[X] →+* Frac K := algebraMap K[X] (Frac K)

def Regular (f : Frac K) (a : K) : Prop :=
  ∃ u v : K[X], v.eval 1 ≠ 0 ∧ f * incl v = incl u ∧
    u.eval 1 = a * v.eval 1

theorem Regular.add {f g : Frac K} {a b : K}
    (hf : Regular f a) (hg : Regular g b) : Regular (f + g) (a + b) := by
  obtain ⟨u, v, hv, hfeq, hfu⟩ := hf
  obtain ⟨w, z, hz, hgeq, hgw⟩ := hg
  refine ⟨u * z + w * v, v * z, ?_, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hv hz
  · simp only [map_mul, map_add]
    rw [add_mul]
    calc
      f * (incl v * incl z) + g * (incl v * incl z) =
          (f * incl v) * incl z + (g * incl z) * incl v := by ring
      _ = incl u * incl z + incl w * incl v := by rw [hfeq, hgeq]
  · simp only [eval_add, eval_mul]
    rw [hfu, hgw]
    ring

theorem Regular.mul {f g : Frac K} {a b : K}
    (hf : Regular f a) (hg : Regular g b) : Regular (f * g) (a * b) := by
  obtain ⟨u, v, hv, hfeq, hfu⟩ := hf
  obtain ⟨w, z, hz, hgeq, hgw⟩ := hg
  refine ⟨u * w, v * z, ?_, ?_, ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hv hz
  · simp only [map_mul]
    calc
      f * g * (incl v * incl z) = (f * incl v) * (g * incl z) := by ring
      _ = incl u * incl w := by rw [hfeq, hgeq]
  · simp only [eval_mul]
    rw [hfu, hgw]
    ring

theorem regular_zero : Regular (0 : Frac K) 0 := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

theorem regular_sum {ι : Type*} (s : Finset ι) (f : ι → Frac K) (a : ι → K)
    (hf : ∀ i ∈ s, Regular (f i) (a i)) :
    Regular (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero (K := K)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      apply Regular.add (hf i (Finset.mem_insert_self i s))
      apply ih
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)

end
end BCMacdonald.Pole

namespace BCMacdonald.Pole
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem incl_injective : Function.Injective (incl (K := K)) :=
  IsFractionRing.injective K[X] (Frac K)

theorem incl_ne {d : K[X]} (hd : d ≠ 0) : incl d ≠ 0 := by
  intro e
  exact hd (incl_injective (by simpa using e))

/-- The equation f d = p allows d(1) = 0. No division at the pole. -/
theorem Regular.toValue {f : Frac K} {a : K} {p d : K[X]}
    (hf : Regular f a) (eq : f * incl d = incl p) : Value p d a := by
  obtain ⟨u,v,hv,e,h⟩ := hf
  refine ⟨u,v,hv, incl_injective ?_,h⟩
  rw [map_mul, map_mul, ← eq, ← e, mul_right_comm]

theorem Regular.unique {f : Frac K} {a b : K} (ha : Regular f a) (hb : Regular f b) :
    a = b := by
  obtain ⟨p,d,hd,eq,hp⟩ := hb
  obtain ⟨u,v,hv,hu,ea⟩ := ha.toValue eq
  have e := congrArg (eval (1 : K)) hu
  rw [eval_mul, eval_mul, hp, ea, mul_right_comm b] at e
  exact mul_right_cancel₀ hv (mul_right_cancel₀ hd e.symm)

theorem regular_ratio {p d : K[X]} (hd : d.eval 1 ≠ 0) :
    Regular (incl p / incl d) (p.eval 1 / d.eval 1) := by
  have ne : d ≠ 0 := fun h => hd (by rw [h, eval_zero])
  exact ⟨p,d,hd,div_mul_cancel₀ _ (incl_ne ne),(div_mul_cancel₀ _ hd).symm⟩

theorem regular_incl (p : K[X]) : Regular (incl p) (p.eval 1) :=
  ⟨p,1,by simp,by simp,by simp⟩

end
end BCMacdonald.Pole

namespace BCMacdonald.Grid
open Polynomial Pole
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {q t : K}

def liftK : K →+* Frac K := incl.comp C

end
end BCMacdonald.Grid

namespace BCMacdonald.Pole
noncomputable section

variable {K ι : Type*} [Field K]

theorem Regular.neg {f : Frac K} {a : K} (h : Regular f a) : Regular (-f) (-a) := by
  obtain ⟨u,v,hv,e,h⟩ := h
  exact ⟨-u,v,hv,by rw [neg_mul,e,map_neg],by rw [Polynomial.eval_neg,h,neg_mul]⟩

theorem Regular.sub {f g : Frac K} {a b : K} (hf : Regular f a) (hg : Regular g b) :
    Regular (f-g) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg a]
  exact hf.add hg.neg

end
end BCMacdonald.Pole
