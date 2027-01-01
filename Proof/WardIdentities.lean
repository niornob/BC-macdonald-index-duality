import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Lagrange
import Proof.LaurentProducts

namespace BCMacdonald.Ward

variable {ι F : Type*} [DecidableEq ι] [Field F]

def weight (s : Finset ι) (a : ι → F) (t : F) (i : ι) : F :=
  ∏ j ∈ s.erase i, ((a i - t*a j)/(a i - a j))

theorem weight_inv (s : Finset ι) (a : ι → F) (t : F) (i : ι)
    (hi : i ∈ s) (ha : ∀ j ∈ s, a j ≠ 0) (ht : t ≠ 0) :
    weight s a t i = t ^ (s.card - 1) * weight s (fun j => (a j)⁻¹) t⁻¹ i := by
  unfold weight
  let e := s.erase i
  calc
    (∏ j ∈ e, (a i - t*a j)/(a i - a j)) =
        ∏ j ∈ e, t * (((a i)⁻¹ - t⁻¹*(a j)⁻¹)/((a i)⁻¹ - (a j)⁻¹)) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjS : j ∈ s := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases heq : a i = a j
      · simp [heq]
      · have hai := ha i hi
        have haj := ha j hjS
        have hden : a i - a j ≠ 0 := sub_ne_zero.mpr heq
        have hdenInv : (a i)⁻¹ - (a j)⁻¹ ≠ 0 := sub_ne_zero.mpr (by
          intro he
          have hInvEq : (a i)⁻¹ = (a j)⁻¹ := he
          apply heq
          calc
            a i = ((a i)⁻¹)⁻¹ := by simp
            _ = ((a j)⁻¹)⁻¹ := by rw [hInvEq]
            _ = a j := by simp)
        rw [← mul_div_assoc, div_eq_div_iff hden hdenInv]
        field_simp [hai, haj, ht]
        ring
    _ = (∏ _j ∈ e, t) *
        ∏ j ∈ e, (((a i)⁻¹ - t⁻¹*(a j)⁻¹)/((a i)⁻¹ - (a j)⁻¹)) := by
      rw [Finset.prod_mul_distrib]
    _ = t ^ e.card *
        ∏ j ∈ e, (((a i)⁻¹ - t⁻¹*(a j)⁻¹)/((a i)⁻¹ - (a j)⁻¹)) := by simp
    _ = t ^ (s.card - 1) *
        ∏ j ∈ e, (((a i)⁻¹ - t⁻¹*(a j)⁻¹)/((a i)⁻¹ - (a j)⁻¹)) := by
      rw [Finset.card_erase_of_mem hi]

theorem weight_pair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ × Bool → F) (t : F) (k : κ) (b : Bool) :
    weight Finset.univ a t (k,b) =
      ((a (k,b) - t*a (k,!b))/(a (k,b) - a (k,!b))) *
        ∏ j ∈ Finset.univ.erase k, ∏ c : Bool,
          ((a (k,b) - t*a (j,c))/(a (k,b) - a (j,c))) := by
  have hset : Finset.univ.erase (k,b) =
      insert (k,!b) ((Finset.univ.erase k) ×ˢ Finset.univ) := by
    ext ⟨j,c⟩
    by_cases hj : j = k
    · subst j
      cases c <;> cases b <;> simp [Finset.mem_erase]
    · simp [Finset.mem_erase, hj]
  have hnot : (k,!b) ∉ (Finset.univ.erase k) ×ˢ Finset.univ := by simp
  unfold weight
  rw [hset, Finset.prod_insert hnot, Finset.prod_product]

end BCMacdonald.Ward

namespace BCMacdonald.Ward

open Polynomial
noncomputable section

def lowProd {ι F : Type*} [Field F] (s : Finset ι) (a : ι → F) : F[X] :=
  ∏ j ∈ s, (1 - C (a j) * X)

private theorem factor_coeff_zero {F : Type*} [Field F] (a : F) (p : F[X]) :
    coeff ((1 - C a * X) * p) 0 = coeff p 0 := by
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero]

theorem low_zero {ι F : Type*} [Field F] (s : Finset ι) (a : ι → F) :
    coeff (lowProd s a) 0 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lowProd]
  | @insert j s hj ih =>
      rw [lowProd, Finset.prod_insert hj]
      change coeff ((1 - C (a j) * X) * lowProd s a) 0 = 1
      rw [factor_coeff_zero, ih]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial Finset
variable {ι F : Type*} [DecidableEq ι] [Field F]

omit [DecidableEq ι] in
private theorem degree_nodes (s : Finset ι) (a : ι → F) :
    (∏ i ∈ s, (X - C (a i))).degree = (s.card : WithBot ℕ) := by
  rw [degree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
  simp

/-- Cleared interpolation formula, valid even at the nodes. -/
theorem partial_fraction_poly (s : Finset ι) (a : ι → F) (t : F)
    (hinj : Set.InjOn a s) :
    (∏ i ∈ s, (X - C (t*a i))) - (∏ i ∈ s, (X - C (a i))) =
      ∑ i ∈ s, C ((1-t)*a i*weight s a t i) *
        ∏ j ∈ s.erase i, (X - C (a j)) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s hinj
  · have hm := monic_prod_X_sub_C (fun i => t*a i) s
    have hn := monic_prod_X_sub_C a s
    have h := degree_sub_lt ((degree_nodes s (fun i => t*a i)).trans
      (degree_nodes s a).symm) hm.ne_zero (hm.trans hn.symm)
    exact h.trans_eq (degree_nodes s _)
  · by_cases hs : s.Nonempty
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        (lt_of_le_of_lt (natDegree_sum_le_of_forall_le s _ (n := s.card - 1) ?_) ?_))
      · intro i hi
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (a j)]
        simp [card_erase_of_mem hi]
      · exact Nat.sub_lt (card_pos.mpr hs) Nat.one_pos
    · simp [not_nonempty_iff_eq_empty.mp hs]
  · intro i hi
    simp only [eval_sub, eval_prod, eval_X, eval_C, eval_finset_sum, eval_mul]
    rw [prod_eq_zero (f := fun j => a i - a j) hi (sub_self (a i)), sub_zero, sum_eq_single_of_mem i hi]
    · have hne : (∏ j ∈ s.erase i, (a i - a j)) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
        exact fun e => (mem_erase.mp hj).1 (hinj (mem_erase.mp hj).2 hi e.symm)
      rw [← mul_prod_erase s (fun j => a i - t*a j) hi, weight, prod_div_distrib,
        mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hne]
      ring
    · intro j hj hji
      rw [prod_eq_zero (f := fun k => a i - a k) (mem_erase.mpr ⟨Ne.symm hji,hi⟩) (sub_self (a i)), mul_zero]

theorem partial_fraction_eval (s : Finset ι) (a : ι → F) (t x : F)
    (hinj : Set.InjOn a s) :
    (∏ i ∈ s, (x - t*a i)) - (∏ i ∈ s, (x - a i)) =
      ∑ i ∈ s, (1-t)*a i*weight s a t i * ∏ j ∈ s.erase i, (x - a j) := by
  simpa only [eval_sub, eval_prod, eval_X, eval_C, eval_finset_sum, eval_mul] using
    congrArg (eval x) (partial_fraction_poly s a t hinj)

theorem partial_fraction (s : Finset ι) (a : ι → F) (t x : F)
    (hinj : Set.InjOn a s) (hx : ∀ i ∈ s, x ≠ a i) :
    (∏ i ∈ s, (x - t*a i)) - (∏ i ∈ s, (x - a i)) =
      (1-t) * (∑ i ∈ s, a i*weight s a t i / (x-a i)) *
        ∏ i ∈ s, (x-a i) := by
  rw [partial_fraction_eval s a t x hinj, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase s (fun j => x - a j) hi, ← mul_assoc, mul_assoc (1-t) (_ / _) _,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hx i hi)), ← mul_assoc]

theorem moment_zero (s : Finset ι) (a : ι → F) (t : F)
    (hinj : Set.InjOn a s) (ha : ∀ i ∈ s, a i ≠ 0) :
    (1-t) * (∑ i ∈ s, weight s a t i) = 1 - t^s.card := by
  have h := partial_fraction s a t 0 hinj fun i hi => (ha i hi).symm
  have h₁ : (∏ i ∈ s, (0 - t*a i)) = t^s.card * (∏ i ∈ s, (0 - a i)) := by
    rw [← prod_const, ← prod_mul_distrib]
    simp
  have h₂ : (∑ i ∈ s, a i * weight s a t i / (0 - a i)) = -∑ i ∈ s, weight s a t i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [zero_sub, div_neg, mul_comm, mul_div_cancel_right₀ _ (ha i hi)]
  rw [h₁, h₂] at h
  apply mul_right_cancel₀ (show (∏ i ∈ s, (0 - a i)) ≠ 0 from
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (ha i hi).symm)
  linear_combination h

omit [DecidableEq ι] in
private theorem scale_nodes (s : Finset ι) (a : ι → F) (x : F) (hx : x ≠ 0) :
    x^s.card * (∏ i ∈ s, (x⁻¹ - a i)) = ∏ i ∈ s, (1 - a i*x) := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, mul_inv_cancel₀ hx, mul_comm x]

theorem partial_fraction_low [Infinite F] (s : Finset ι) (a : ι → F) (t : F)
    (hinj : Set.InjOn a s) :
    lowProd s (fun i => t*a i) - lowProd s a =
      X * (∑ i ∈ s, C ((1-t)*a i*weight s a t i) * lowProd (s.erase i) a) := by
  apply Polynomial.funext
  intro x
  simp only [lowProd, eval_sub, eval_prod, eval_one, eval_mul, eval_C, eval_X, eval_finset_sum]
  by_cases hx : x = 0
  · simp [hx]
  rw [← scale_nodes s (fun i => t*a i) x hx, ← scale_nodes s a x hx, ← mul_sub,
    partial_fraction_eval s a t _ hinj, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← scale_nodes (s.erase i) a x hx, ← prod_const (s := s),
    ← mul_prod_erase s (fun _ => x) hi, prod_const]
  ring

end BCMacdonald.Ward

namespace BCMacdonald.Ward

open scoped BigOperators

variable {κ F : Type*} [Fintype κ]

theorem prod_at_square (a : κ × Bool → F) (t x : F)
    [CommRing F]
    (ha : ∀ i, a (i, true) * a (i, false) = 1) (hx : x^2 = t) :
    (∏ i, (x - t * a i)) = t ^ Fintype.card κ * ∏ i, (x - a i) := by
  classical
  have hpair (i : κ) :
      (x - t * a (i, true)) * (x - t * a (i, false)) =
        t * ((x - a (i, true)) * (x - a (i, false))) := by
    linear_combination (1-t) * hx + t * (t-1) * ha i
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool]
  calc
    ∏ i, (x - t * a (i, true)) * (x - t * a (i, false)) =
        ∏ i, t * ((x - a (i, true)) * (x - a (i, false))) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact hpair i
    _ = (∏ i, t) * ∏ i, ((x - a (i, true)) * (x - a (i, false))) :=
      Finset.prod_mul_distrib
    _ = t ^ Fintype.card κ * ∏ i, ((x - a (i, true)) * (x - a (i, false))) := by simp

theorem sum_inv_pair (a : κ × Bool → F)
    [Field F] (ha : ∀ i, a (i, true) * a (i, false) = 1) (f : F → F) :
    (∑ i, f ((a i)⁻¹)) = ∑ i, f (a i) := by
  classical
  have hinvT (i : κ) : (a (i, true))⁻¹ = a (i, false) := by
    have hne : a (i, true) ≠ 0 := by
      intro hz
      have h := ha i
      rw [hz] at h
      simp at h
    field_simp [hne]
    simpa [mul_comm] using (ha i).symm
  have hinvF (i : κ) : (a (i, false))⁻¹ = a (i, true) := by
    have hne : a (i, false) ≠ 0 := by
      intro hz
      have h := ha i
      rw [hz, mul_zero] at h
      simp at h
    field_simp [hne]
    simpa [mul_comm] using (ha i).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hinvT, hinvF]
  ac_rfl

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

omit [DecidableEq κ] [Fintype κ] in
theorem pair_ne_zero (a : κ × Bool → F) (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (i : κ × Bool) : a i ≠ 0 := by
  obtain ⟨i, b⟩ := i
  cases b
  · exact right_ne_zero_of_mul_eq_one (hp i)
  · exact left_ne_zero_of_mul_eq_one (hp i)

theorem reflect_weight (a : κ × Bool → F) (t : F)
    (hp : ∀ i, a (i,true) * a (i,false) = 1) (ht : t ≠ 0) (f : F → F) :
    (∑ i, f ((a i)⁻¹) * weight univ a t i) =
      t^(2*Fintype.card κ-1) *
        ∑ i, f ((a i)⁻¹) * weight univ (fun j => (a j)⁻¹) t⁻¹ i := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [weight_inv univ a t i hi (fun j _ => pair_ne_zero a hp j) ht,
    card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card κ)]
  ring

variable [Infinite F]

end BCMacdonald.Ward

namespace BCMacdonald.Ward

variable {F : Type*} [Field F]

def qinv (t a : F) : QuadraticAlgebra F t 0 :=
  ⟨-a / (a^2-t), -1 / (a^2-t)⟩

theorem qinv_mul (t a : F) (ha : a^2 ≠ t) :
    qinv t a * ((⟨0, 1⟩ : QuadraticAlgebra F t 0) - algebraMap F (QuadraticAlgebra F t 0) a) = 1 := by
  ext <;> simp [qinv, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;>
    field_simp [sub_ne_zero.mpr ha] <;> ring

theorem qroot_sq (t : F) :
    (⟨0, 1⟩ : QuadraticAlgebra F t 0)^2 = algebraMap F (QuadraticAlgebra F t 0) t := by
  rw [pow_two]
  calc
    (⟨0, 1⟩ : QuadraticAlgebra F t 0) * ⟨0, 1⟩ = ⟨t, 0⟩ := by
      exact QuadraticAlgebra.omega_mul_omega_eq_mk (R := F) (a := t) (b := 0)
    _ = algebraMap F (QuadraticAlgebra F t 0) t := by ext <;> simp

theorem qinv_re (t a b : F) :
    (algebraMap F (QuadraticAlgebra F t 0) b * qinv t a).re = -(b*a/(a^2-t)) := by
  simp [qinv]
  ring

theorem qinv_im (t a b : F) :
    (algebraMap F (QuadraticAlgebra F t 0) b * qinv t a).im = -(b/(a^2-t)) := by
  simp [qinv]
  ring

end BCMacdonald.Ward

/-! The two correction terms from the short roots. The generator of the
quadratic algebra satisfies x² = t even when t has no square root in F.
We only invert the linear factors whose explicit inverses have been checked. -/
namespace BCMacdonald.Ward
open Polynomial Finset
variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

theorem paired_resolvent {R : Type*} [CommRing R] [Algebra F R]
    (a : κ × Bool → F) (t : F) (x : R) (b : κ × Bool → R)
    (hinj : Function.Injective a)
    (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (hx : x^2 = algebraMap F R t)
    (hb : ∀ i, b i * (x - algebraMap F R (a i)) = 1) :
    algebraMap F R (t^Fintype.card κ - 1) =
      ∑ i, algebraMap F R ((1-t)*a i*weight univ a t i) * b i := by
  let f := algebraMap F R
  let d := fun i => x - f (a i)
  have he := congrArg (aeval x) (partial_fraction_poly univ a t hinj.injOn)
  simp only [map_sub, map_prod, aeval_X, aeval_C, map_sum, map_mul] at he
  have hp' : ∀ i, f (a (i,true)) * f (a (i,false)) = 1 := by
    intro i
    rw [← map_mul, hp i, map_one]
  rw [prod_at_square (fun i => f (a i)) (f t) x hp' hx] at he
  have hd : (∏ i, b i) * (∏ i, d i) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => hb i
  have hcancel : ∀ u v : R, u * (∏ i, d i) = v * (∏ i, d i) → u = v := by
    intro u v h
    calc
      u = u * ((∏ i, b i) * ∏ i, d i) := by rw [hd, mul_one]
      _ = (∏ i, b i) * (u * ∏ i, d i) := by ring
      _ = v * ((∏ i, b i) * ∏ i, d i) := by rw [h]; ring
      _ = v := by rw [hd, mul_one]
  apply hcancel
  rw [map_sub, map_one, map_pow, sub_mul, one_mul, sum_mul]
  refine he.trans (sum_congr rfl fun i _ => ?_)
  rw [← mul_prod_erase univ d (mem_univ i), ← mul_assoc, mul_assoc _ (b i) (d i),
    show b i * d i = 1 from hb i, mul_one]
  simp only [map_mul, map_sub, d, f]

/-- The projections at the quadratic generator determine both sums at once. -/
theorem paired_corrections (a : κ × Bool → F) (t : F)
    (hinj : Function.Injective a) (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (hne : ∀ i, a i ^ 2 ≠ t) :
    (∑ i, (1-t)*a i*weight univ a t i / (a i ^ 2 - t)) = 0 ∧
    (∑ i, (1-t)*a i*weight univ a t i * a i / (a i ^ 2 - t)) =
      1 - t^Fintype.card κ := by
  have he := paired_resolvent a t (⟨0,1⟩ : QuadraticAlgebra F t 0)
    (fun i => qinv t (a i)) hinj hp (qroot_sq t) fun i => qinv_mul t (a i) (hne i)
  have h₀ := congrArg (QuadraticAlgebra.imₗ t 0) he
  have h₁ := congrArg (QuadraticAlgebra.reₗ t 0) he
  rw [map_sum] at h₀ h₁
  simp only [QuadraticAlgebra.imₗ_apply, QuadraticAlgebra.algebraMap_im, qinv_im,
    sum_neg_distrib] at h₀
  simp only [QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.algebraMap_re, qinv_re,
    sum_neg_distrib] at h₁
  constructor
  · exact neg_eq_zero.mp h₀.symm
  · linear_combination h₁

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

def shortWeight (a : κ × Bool → F) (t : F) (i : κ × Bool) : F :=
  weight univ a t i * ((a i + 1)*(a i - t)/(a i^2-t))

private theorem short_sub (a : κ × Bool → F) (t : F) (i : κ × Bool)
    (hne : a i^2 ≠ t) :
    shortWeight a t i - weight univ a t i =
      (1-t)*a i*weight univ a t i / (a i^2-t) := by
  unfold shortWeight
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem short_zero (a : κ × Bool → F) (t : F)
    (hinj : Function.Injective a) (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (hne : ∀ i, a i ^ 2 ≠ t) :
    ∑ i, shortWeight a t i = ∑ i, weight univ a t i := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  exact (sum_congr rfl fun i _ => short_sub a t i (hne i)).trans
    (paired_corrections a t hinj hp hne).1

theorem short_one (a : κ × Bool → F) (t : F)
    (hinj : Function.Injective a) (hp : ∀ i, a (i,true) * a (i,false) = 1)
    (hne : ∀ i, a i ^ 2 ≠ t) :
    (∑ i, a i * shortWeight a t i) - (∑ i, a i * weight univ a t i) =
      1 - t^Fintype.card κ := by
  rw [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) (paired_corrections a t hinj hp hne).2
  intro i _
  rw [← mul_sub, short_sub a t i (hne i), ← mul_div_assoc, mul_comm (a i)]

/-- Consecutive powers f,g,h may start at a negative exponent. -/
theorem short_step (a : κ × Bool → F) (t : F) (hne : ∀ i, a i ^ 2 ≠ t)
    (f g h : κ × Bool → F) (hf : ∀ i, a i * f i = g i) (hg : ∀ i, a i * g i = h i) :
    (∑ i, h i * shortWeight a t i) - (∑ i, h i * weight univ a t i) =
      t * ((∑ i, f i * shortWeight a t i) - (∑ i, f i * weight univ a t i)) +
      (1-t) * ∑ i, g i * weight univ a t i := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← mul_sub, short_sub a t i (hne i), ← hg i, ← hf i]
  field_simp [sub_ne_zero.mpr (hne i)]
  ring

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

structure Letters (a : κ × Bool → F) (t s p y e G : F) : Prop where
  pos : 0 < Fintype.card κ
  inj : Function.Injective a
  pair : ∀ i, a (i,true) * a (i,false) = 1
  t0 : t ≠ 0
  t1 : t ≠ 1
  scale : s = t^(Fintype.card κ - 1)
  first : (∑ i, a i) = p
  second : (∑ i, (a i)^2) = y
  elementary : p^2 = y + 2*e
  geom : (1-t^2)*G = 1-(t*s)^2

variable [CharZero F] [Infinite F] {a : κ × Bool → F} {t s p y e G : F}

/- The test linear in a times the sum over all other pairs. -/

end BCMacdonald.Ward

/-! Rational factors produced by deleting and adding the end terms in the
finite shifted product. The shift-to-polynomial identity is a separate step. -/
namespace BCMacdonald.Ward
open Finset
variable {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F]

def pairEdges (a : κ × Bool → F) (t : F) (i : κ × Bool) : F :=
  ∏ j ∈ univ.erase i.1, ∏ c : Bool, (a i-t*a (j,c))/(a i-a (j,c))

theorem weight_edges (a : κ × Bool → F) (t : F)
    (hp : ∀ i, a (i,true) * a (i,false) = 1) (i : κ × Bool) :
    weight univ a t i = (a i^2-t)/(a i^2-1) * pairEdges a t i := by
  obtain ⟨k,b⟩ := i
  have he : a (k,b)*a (k,!b) = 1 := by
    cases b
    · exact (mul_comm _ _).trans (hp k)
    · exact hp k
  rw [weight_pair, pairEdges]
  congr 1
  rw [← mul_div_mul_left _ _ (pair_ne_zero a hp (k,b)), mul_sub, mul_sub,
    mul_left_comm (a (k,b)) t, he, mul_one, pow_two]

theorem short_edges (a : κ × Bool → F) (t : F)
    (hp : ∀ i, a (i,true) * a (i,false) = 1) (i : κ × Bool)
    (h₁ : a i^2 ≠ 1) (ht : a i^2 ≠ t) :
    shortWeight a t i = (a i-t)/(a i-1) * pairEdges a t i := by
  have hm : a i ≠ 1 := fun e => h₁ (by rw [e, one_pow])
  rw [shortWeight, weight_edges a t hp i]
  field_simp [sub_ne_zero.mpr h₁, sub_ne_zero.mpr ht, sub_ne_zero.mpr hm]
  ring

theorem long_edges (a : κ × Bool → F) (q t : F)
    (hp : ∀ i, a (i,true) * a (i,false) = 1) (i : κ × Bool)
    (hq : a i^2 ≠ q) :
    (a i - q*(a i)⁻¹) *
        ((a i^2-t)/(a i^2-1) * ((a i^2-q*t)/(a i^2-q)) * pairEdges a t i) =
      (a i - q*t*(a i)⁻¹) * weight univ a t i := by
  have h : (a i - q*(a i)⁻¹) * ((a i^2-q*t)/(a i^2-q)) = a i - q*t*(a i)⁻¹ := by
    field_simp [pair_ne_zero a hp i, sub_ne_zero.mpr hq]
  rw [weight_edges a t hp i, ← h]
  ring

omit [DecidableEq κ] in
theorem letters_of_pair [CharZero F] (a : κ × Bool → F) (t : F)
    (hn : 0 < Fintype.card κ) (hinj : Function.Injective a)
    (hp : ∀ i, a (i,true) * a (i,false) = 1) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    Letters a t (t^(Fintype.card κ-1)) (∑ i, a i) (∑ i, (a i)^2)
      (((∑ i, a i)^2 - ∑ i, (a i)^2)/2) (∑ j ∈ range (Fintype.card κ), (t^2)^j) := by
  refine ⟨hn,hinj,hp,ht,ht1,rfl,rfl,rfl,?_,?_⟩
  · rw [mul_div_cancel₀ _ (two_ne_zero : (2:F) ≠ 0)]
    ring
  · rw [mul_comm, geom_sum_mul_neg, ← pow_succ', Nat.sub_add_cancel hn, ← pow_mul,
      Nat.mul_comm, pow_mul]

end BCMacdonald.Ward

/-! The signed torus coordinates satisfy the paired-alphabet hypotheses. -/
namespace BCMacdonald.Ward
open Kernel.Formal SD3 SD3.Graded
noncomputable section

variable {n : ℕ}

def coords (n : ℕ) (i : Fin n × Bool) : K n := (torus n).signed i.1 i.2

theorem atom_inj {u v : Power n} (h : embed (atom u 1) = embed (atom v 1)) : u = v := by
  by_contra e
  have he := congrArg (fun f : Poly n => f u) (injective h)
  simp [atom, e] at he

theorem coords_inj (n : ℕ) : Function.Injective (coords n) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := atom_inj (u := (0,0,signedUnit i b)) (v := (0,0,signedUnit j c)) h
  have hh := congrArg (fun p : Power n => p.2.2 i) he
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp_all [signedUnit]
  · cases b <;> simp [signedUnit, hij] at hh

theorem coords_sq_ne (i : Fin n × Bool) (m : ℕ) (hm : 0 < m) :
    coords n i ^ 2 ≠ Q n ^ m := by
  intro h
  rw [coords, Kernel.Character.signed, pow_two, ← (torus n).add, q_pow] at h
  have e := atom_inj (u := (0,0,signedUnit i.1 i.2 + signedUnit i.1 i.2))
    (v := (m,0,0)) h
  have := congrArg Prod.fst e
  simp at this
  omega

theorem coords_letters (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Letters (coords n) ((Q n)^m) (((Q n)^m)^(n-1)) (∑ i, coords n i)
      (∑ i, (coords n i)^2) (((∑ i, coords n i)^2 - ∑ i, (coords n i)^2)/2)
      (∑ j ∈ Finset.range n, (((Q n)^m)^2)^j) := by
  letI := char_zero n
  have hq : (Q n)^m ≠ 0 := by
    rw [q_pow]
    intro h
    have e := injective (h.trans (map_zero embed).symm)
    simp [atom] at e
  have hu : (Q n)^m ≠ 1 := fun e => q_units n m hm (sub_eq_zero.mpr e.symm)
  simpa only [Fintype.card_fin] using letters_of_pair (coords n) ((Q n)^m)
    (by simpa using hn) (coords_inj n) (torus n).inverse_pair hq hu

end
end BCMacdonald.Ward

/-! Only the pairs incident to the chosen coordinate contribute. Split
the product according to which position that coordinate occupies. -/
namespace BCMacdonald.Ward
open SD3 Finset

theorem incident_reindex {n : ℕ} {M : Type*} [CommMonoid M] (k : Fin n) (g : Fin n → M) :
    (∏ p : PairIndex n, (if p.1.1 = k then g p.1.2 else 1) *
        (if p.1.2 = k then g p.1.1 else 1)) = ∏ j ∈ univ.erase k, g j := by
  classical
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter]
  have hr : (∏ p ∈ univ.filter (fun p : PairIndex n => p.1.1 = k), g p.1.2) =
      ∏ j ∈ univ.filter (fun j => k < j), g j := by
    refine prod_bij (fun p _ => p.1.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 ▸ p.2⟩
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    · intro j hj
      exact ⟨⟨(k,j),(mem_filter.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _,rfl⟩, rfl⟩
  have hl : (∏ p ∈ univ.filter (fun p : PairIndex n => p.1.2 = k), g p.1.1) =
      ∏ j ∈ univ.filter (fun j => j < k), g j := by
    refine prod_bij (fun p _ => p.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 ▸ p.2⟩
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
    · intro j hj
      exact ⟨⟨(j,k),(mem_filter.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _,rfl⟩, rfl⟩
  have hd : Disjoint (univ.filter (fun j => k < j)) (univ.filter (fun j => j < k)) := by
    exact disjoint_left.mpr fun _ h h' => lt_asymm (mem_filter.mp h).2 (mem_filter.mp h').2
  rw [hr,hl,← prod_union hd]
  congr 1
  ext j
  simp only [mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
  exact or_comm.trans ne_iff_lt_or_gt.symm

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded Kernel Kernel.Formal
noncomputable section
variable {n : ℕ}

def factor (w : Weight n) (k : ℕ) : Poly n := 1 - atom (k,0,w) 1

def segment (w : Weight n) (a m : ℕ) : Poly n :=
  ∏ j ∈ Finset.range m, factor w (a+j)

def base (n : ℕ) (c : ℤ) (m : ℕ) : Poly n :=
  ∏ l : Label n, segment (SD3.root c l) 0 m

theorem embed_factor (w : Weight n) (j : ℕ) :
    embed (factor w j) = 1 - Q n ^ j * (torus n).val w := by
  rw [factor, map_sub, map_one, q_pow, torus, ← map_mul, atom_mul, one_mul]
  simp

theorem base_slice (n : ℕ) (c : ℤ) (m : ℕ) :
    base n c m = slice n c m 0 := by
  apply injective
  rw [base, map_prod, ← coeff_integrand, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Character.integrand, map_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro l _
  simp only [segment, map_prod, zero_add, embed_factor, slot, map_mul,
    PowerSeries.constantCoeff_C, geom, PowerSeries.constantCoeff_mk, pow_zero,
    mul_one, Character.site]
  exact (Fin.prod_univ_eq_prod_range (fun j => 1 - Q n ^ j *
    (torus n).val (SD3.root c l)) m).symm

def reversePower (n : ℕ) : Power n →+ Power n where
  toFun u := (u.1,u.2.1,-u.2.2)
  map_zero' := by simp
  map_add' u v := by simp [add_comm]

def reflect (n : ℕ) : Poly n →+* Poly n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (reversePower n)

theorem reflect_atom (k b : ℤ) (w : Weight n) (a : ℤ) :
    reflect n (atom (k,b,w) a) = atom (k,b,-w) a := by
  simp [reflect, atom, AddMonoidAlgebra.mapDomainRingHom, reversePower]

theorem read_reflect (k b : ℤ) (f : Poly n) :
    readCT k b (reflect n f) = readCT k b f := by
  have inv : Function.Involutive (reversePower n) := by
    rintro ⟨u,v,w⟩
    change (u,v,- -w) = (u,v,w)
    rw [neg_neg]
  change (AddMonoidAlgebra.mapDomain (reversePower n) f) (k,b,0) = f (k,b,0)
  have he : reversePower n (k,b,0) = (k,b,0) := by simp [reversePower]
  rw [← he, Finsupp.mapDomain_apply inv.injective, he]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open SD3 SD3.Graded

noncomputable section

variable {n : ℕ}

def shear (L : Weight n →+ ℤ) : Power n →+ Power n where
  toFun u := (u.1 + L u.2.2, u.2.1, u.2.2)
  map_zero' := by ext <;> simp
  map_add' := by
    rintro ⟨k, b, w⟩ ⟨k', b', w'⟩
    apply Prod.ext
    · change k + k' + L (w + w') = (k + L w) + (k' + L w')
      rw [L.map_add]
      ring
    · apply Prod.ext <;> rfl

theorem shear_injective (L : Weight n →+ ℤ) : Function.Injective (shear L) := by
  intro u v huv
  rcases u with ⟨k, b, w⟩
  rcases v with ⟨k', b', w'⟩
  change (k + L w, b, w) = (k' + L w', b', w') at huv
  have hk : k + L w = k' + L w' := congrArg Prod.fst huv
  have hb : b = b' := congrArg (fun z : Power n => z.2.1) huv
  have hw : w = w' := congrArg (fun z : Power n => z.2.2) huv
  rw [hw] at hk
  have hk' : k = k' := add_right_cancel hk
  subst k'
  subst b'
  subst w'
  rfl

def shift (L : Weight n →+ ℤ) : Poly n →+* Poly n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (shear L)

theorem shift_atom (L : Weight n →+ ℤ) (k b : ℤ) (w : Weight n) (a : ℤ) :
    shift L (atom (k,b,w) a) = atom (k+L w,b,w) a := by
  simp [shift, atom, shear, AddMonoidAlgebra.mapDomainRingHom]

theorem read_shift (L : Weight n →+ ℤ) (k b : ℤ) (f : Poly n) :
    readCT k b (shift L f) = readCT k b f := by
  change (AddMonoidAlgebra.mapDomain (shear L) f) (k,b,0) = f (k,b,0)
  have hs : shear L (k,b,(0 : Weight n)) = (k,b,0) := by
    ext <;> simp [shear]
  rw [← hs, Finsupp.mapDomain_apply (shear_injective L)]
  rw [hs]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

variable {R : Type*} [CommMonoid R]

theorem range_swap (f : ℕ → R) (m d : ℕ) :
    (∏ j ∈ Finset.range m, f (d+j)) * (∏ j ∈ Finset.range d, f j) =
      (∏ j ∈ Finset.range m, f j) * (∏ j ∈ Finset.range d, f (m+j)) := by
  calc
    (∏ j ∈ Finset.range m, f (d+j)) * (∏ j ∈ Finset.range d, f j) =
        (∏ j ∈ Finset.range d, f j) * (∏ j ∈ Finset.range m, f (d+j)) := mul_comm _ _
    _ = ∏ j ∈ Finset.range (d+m), f j := by rw [Finset.prod_range_add]
    _ = ∏ j ∈ Finset.range (m+d), f j := by rw [Nat.add_comm]
    _ = (∏ j ∈ Finset.range m, f j) * (∏ j ∈ Finset.range d, f (m+j)) := by
      rw [Finset.prod_range_add]

end BCMacdonald.Ward

namespace BCMacdonald.Ward

open SD3
variable {n : ℕ}

private theorem signed_flip (i : Fin n) (s : Bool) :
    SD3.signedUnit i (!s) = - SD3.signedUnit i s := by
  funext k
  cases s <;> by_cases hk : k = i <;> simp [SD3.signedUnit, hk]

def flipLabel (n : ℕ) : Equiv.Perm (Label n) where
  toFun
    | .inl (i, s) => .inl (i, !s)
    | .inr (ij, s, t) => .inr (ij, !s, !t)
  invFun
    | .inl (i, s) => .inl (i, !s)
    | .inr (ij, s, t) => .inr (ij, !s, !t)
  left_inv := by
    intro l
    cases l with
    | inl x => rcases x with ⟨i, s⟩; cases s <;> rfl
    | inr x => rcases x with ⟨ij, s, t⟩; cases s <;> cases t <;> rfl
  right_inv := by
    intro l
    cases l with
    | inl x => rcases x with ⟨i, s⟩; cases s <;> rfl
    | inr x => rcases x with ⟨ij, s, t⟩; cases s <;> cases t <;> rfl

theorem root_flip (c : ℤ) (l : Label n) :
    SD3.root c (flipLabel n l) = - SD3.root c l := by
  cases l with
  | inl x =>
      rcases x with ⟨i, s⟩
      simp only [flipLabel, SD3.root]
      rw [signed_flip]
      funext t
      change c * (-SD3.signedUnit i s t) = -(c * SD3.signedUnit i s t)
      ring
  | inr x =>
      rcases x with ⟨ij, s, t'⟩
      simp only [flipLabel, SD3.root]
      rw [signed_flip, signed_flip]
      funext k
      change -SD3.signedUnit ij.val.1 s k + -SD3.signedUnit ij.val.2 t' k =
        -(SD3.signedUnit ij.val.1 s k + SD3.signedUnit ij.val.2 t' k)
      ring

end BCMacdonald.Ward
