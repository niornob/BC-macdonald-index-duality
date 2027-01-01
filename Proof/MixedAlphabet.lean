import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Proof.MixedWeights
import Proof.RankMoments

namespace BCMacdonald.Ward
open PowerSeries Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem mixEuler (A B p : ℕ → F) (t : F)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r = A r - B r) :
    scaledE A 1 * Kernel.series 0 t (fun k => p (k+1)) = scaledE B 1 := by
  have hdriver : Kernel.driver 0 0 (fun k => -A (k+1)) +
      Kernel.driver 0 t (fun k => p (k+1)) = Kernel.driver 0 0 (fun k => -B (k+1)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [Kernel.driver]
    | succ k =>
        have hh := h (k+1) (by omega)
        simp [Kernel.driver, Shifts.scale]
        linear_combination hh
  have hdriver' := hdriver
  simp only [Kernel.driver] at hdriver'
  rw [Kernel.unique 0 0 _ (scaledE B 1) (scaledE_constant B 1) (scaledE_euler B 1)]
  apply Kernel.unique
  · rw [map_mul, scaledE_constant, Kernel.series_constant, one_mul]
  · rw [Kernel.euler_mul, scaledE_euler, Kernel.euler_series]
    simp only [Kernel.driver, one_pow, one_mul]
    rw [← hdriver']
    ring

theorem mixEuler_coeff (A B p : ℕ → F) {t : F} (ht : t ≠ 1)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r = A r - B r) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), signedE A j * ratioCoeff p t (n-j)) = signedE B n := by
  have heq := congrArg (coeff n) (mixEuler A B p t h)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at heq
  rw [← ratio_kernel p ht] at heq
  simp only [coeff_mk, scaledE, one_pow, one_mul] at heq
  simpa only [Nat.succ_eq_add_one] using heq

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset

variable {F ι : Type*} [Field F] [DecidableEq ι]

def mixPowers (s : Finset ι) (a ρ : ι → F) (t : F) (r : ℕ) :=
  ∑ i ∈ s, ((1 - (ρ i)^r)/(1-t^r)) * a i^r

omit [DecidableEq ι] in
theorem mixPowers_driver (s : Finset ι) (a ρ : ι → F) (t : F)
    (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1) (r : ℕ) (hr : 0 < r) :
    (1-t^r)*mixPowers s a ρ t r =
      (∑ i ∈ s, a i^r) - ∑ i ∈ s, (ρ i*a i)^r := by
  classical
  rw [mixPowers, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hden : 1 - t^r ≠ 0 := sub_ne_zero.mpr (Ne.symm (ht r hr))
  field_simp [hden]
  rw [mul_pow]
  ring

theorem mixPowers_update (s : Finset ι) (a ρ : ι → F) (t : F)
    (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1) {i : ι} (hi : i ∈ s) (u w : F)
    (huw : (ρ i = t ∧ w = u) ∨ (ρ i = u ∧ w = t)) :
    (fun k => mixPowers s (Function.update a i (w*a i)) ρ t (k+1)) =
      replaceLetter (fun k => mixPowers s a ρ t (k+1)) (a i) u := by
  funext k
  let r := k+1
  have hr : 0 < r := by dsimp [r]; omega
  have hden : 1-t^r ≠ 0 := sub_ne_zero.mpr (Ne.symm (ht r hr))
  rw [replaceLetter, mixPowers, mixPowers]
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi]
  have htail : (∑ j ∈ s.erase i,
      (1-ρ j^r)/(1-t^r) * (Function.update a i (w*a i) j)^r) =
      ∑ j ∈ s.erase i, (1-ρ j^r)/(1-t^r) * a j^r := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hhead : (1-ρ i^r)/(1-t^r) * (w*a i)^r =
      (1-ρ i^r)/(1-t^r) * a i^r + (u^r-1)*a i^r := by
    rcases huw with ⟨hρ, rfl⟩ | ⟨hρ, rfl⟩
    · rw [hρ]
      have ht' : 1-t^r ≠ 0 := hden
      field_simp [ht']
      rw [mul_pow]
      ring
    · rw [hρ]
      field_simp [hden]
      rw [mul_pow]
      ring
  simp only [r, Function.update_self] at htail hhead ⊢
  rw [htail]
  rw [hhead]
  ring

end BCMacdonald.Ward

/-! The mixed node expansion at infinity, without assuming the nodes
form an ordinary alphabet. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [DecidableEq ι]

theorem mix_convolution (s : Finset ι) (a ρ : ι → F) (hinj : Set.InjOn a s)
    (k : ℕ) :
    (lowProd s (fun i => ρ i*a i)).coeff (k+1) - (lowProd s a).coeff (k+1) =
      ∑ j ∈ range (k+1), (lowProd s a).coeff j *
        (∑ i ∈ s, a i ^ (k+1-j) * mixWeight s a ρ i) := by
  have h := congrArg (fun p : Polynomial F => p.coeff (k+1)) (mix_fraction_low s a ρ hinj)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul] at h
  rw [h, ← low_convolve]
  exact sum_congr rfl fun i _ => by ring

theorem mix_ratio (s : Finset ι) (a ρ : ι → F) (hinj : Set.InjOn a s)
    (p : ℕ → F) {t : F} (ht : t ≠ 1)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r =
      (∑ i ∈ s, a i^r) - ∑ i ∈ s, (ρ i*a i)^r)
    (r : ℕ) (hr : 0 < r) :
    ratioCoeff p t r = ∑ i ∈ s, a i^r * mixWeight s a ρ i := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hc := mixEuler_coeff (fun j => ∑ i ∈ s, a i^j)
      (fun j => ∑ i ∈ s, (ρ i*a i)^j) p ht h (k+1)
    simp only [signedE_eq s a, signedE_eq s (fun i => ρ i*a i)] at hc
    rw [sum_range_succ, Nat.sub_self, show ratioCoeff p t 0 = 1 by simp [ratioCoeff],
      mul_one, ← eq_sub_iff_add_eq, mix_convolution s a ρ hinj, sum_range_succ',
      sum_range_succ', low_zero, Nat.sub_zero, one_mul, one_mul] at hc
    have he : (∑ j ∈ range k, (lowProd s a).coeff (j+1) * ratioCoeff p t (k+1-(j+1))) =
        ∑ j ∈ range k, (lowProd s a).coeff (j+1) *
          (∑ i ∈ s, a i^(k+1-(j+1)) * mixWeight s a ρ i) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [ih _ (by omega) (by omega)]
    rw [he] at hc
    exact add_left_cancel hc

end
end BCMacdonald.Ward

/-! Mixed hook, equation (3), for arbitrary finite alphabets, including
the empty alphabet. Distinctness is required only before specialization. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [DecidableEq ι]

theorem mix_vertexA (s : Finset ι) (a ρ : ι → F) (hinj : Set.InjOn a s)
    (t : F) (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1) (r : ℕ) :
    eval (fun k => mixPowers s a ρ t (k+1)) (vertexA t r) =
      (if r = 0 then 1 - ∑ i ∈ s, mixWeight s a ρ i else 0) +
        ∑ i ∈ s, a i^r * mixWeight s a ρ i := by
  have ht1 : t ≠ 1 := by simpa using ht 1 one_pos
  rw [vertexA_ratio (mixPowers s a ρ t) ht1]
  by_cases hr : r = 0
  · simp [hr,ratioCoeff]
  · rw [if_neg hr, zero_add]
    exact mix_ratio s a ρ hinj _ ht1 (mixPowers_driver s a ρ t ht) r (Nat.pos_of_ne_zero hr)

def mixEval (s : Finset ι) (a ρ : ι → F) (t : F) :=
  eval (fun k => mixPowers s a ρ t (k+1))

theorem mix_vertex_zero (s : Finset ι) (a ρ : ι → F) (hinj : Set.InjOn a s)
    (u t : F) (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1)
    (w : ι → F) (hw : ∀ i ∈ s, (ρ i = t ∧ w i = u) ∨ (ρ i = u ∧ w i = t))
    (f : MvPolynomial ℕ F) :
    mixEval s a ρ t (vertexMode u t 0 f) =
      mixEval s a ρ t f + ∑ i ∈ s, mixWeight s a ρ i *
        (mixEval s (Function.update a i (w i*a i)) ρ t f - mixEval s a ρ t f) := by
  unfold mixEval
  rw [eval_vertexMode_zero]
  simp only [mix_vertexA s a ρ hinj t ht, add_mul, sum_add_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [if_pos rfl, vertexShift_coeff_zero]
    conv_rhs => simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sub_mul, one_mul, sub_add_eq_add_sub, ← add_sub_assoc]
    congr 2
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [mixPowers_update s a ρ t ht hi u (w i) (hw i hi), ← eval_vertexShift,
      Polynomial.eval₂_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  · intro j _ hj
    rw [if_neg hj, zero_mul]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] {n : ℕ}

def mixImage (ρ : Fin n → F) (t : F) : MvPolynomial ℕ F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun k => ∑ i, C ((1-(ρ i)^(k+1))/(1-t^(k+1))) * X i^(k+1)

theorem mixImage_eval (ρ : Fin n → F) (t : F) (p : MvPolynomial ℕ F)
    (φ : MvPolynomial (Fin n) F →+* E) (ψ : F →+* E)
    (hc : ∀ c, φ (C c) = ψ c) :
    φ (mixImage ρ t p) = mixEval univ (fun j => φ (X j)) (fun j => ψ (ρ j))
      (ψ t) (MvPolynomial.map ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [mixEval,mixImage,hc]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    congr 1
    simp [mixEval,mixImage,mixPowers,map_div₀,hc]

theorem mixImage_scale (ρ : Fin n → F) (t : F) (p : MvPolynomial ℕ F)
    (φ : MvPolynomial (Fin n) F →+* E) (ψ : F →+* E)
    (hc : ∀ c, φ (C c) = ψ c) (i : Fin n) (w : F) :
    φ (mixScale i w (mixImage ρ t p)) =
      mixEval univ (Function.update (fun j => φ (X j)) i (ψ w * φ (X i)))
        (fun j => ψ (ρ j)) (ψ t) (MvPolynomial.map ψ p) := by
  let f := φ.comp (mixScale i w).toRingHom
  have hf (c : F) : f (C c) = ψ c := by simp [f,mixScale,hc]
  have hx : (fun j => f (X j)) = Function.update (fun j => φ (X j)) i (ψ w * φ (X i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [f,mixScale,hc]
    · simp [f,mixScale,hj]
  have he := mixImage_eval ρ t p f ψ hf
  rw [hx] at he
  exact he

variable [CharZero F] [CharZero E]

theorem mixImage_equation (ρ w : Fin n → F) (u t : F)
    (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1)
    (hw : ∀ i, (ρ i = t ∧ w i = u) ∨ (ρ i = u ∧ w i = t))
    (p : MvPolynomial ℕ F) (e : F) (he : vertexMode u t 0 p = e • p)
    (φ : MvPolynomial (Fin n) F →+* E) (hφ : Function.Injective φ) :
    φ (C (e-1) * mixImage ρ t p) =
      ∑ i, mixWeight univ (fun j => φ (X j)) (fun j => φ (C (ρ j))) i *
        φ (mixScale i (w i) (mixImage ρ t p) - mixImage ρ t p) := by
  let ψ := φ.comp (C : F →+* MvPolynomial (Fin n) F)
  have hc (c : F) : φ (C c) = ψ c := rfl
  have hi : Function.Injective (fun i : Fin n => φ (X i)) := hφ.comp X_injective
  have ht' (r : ℕ) (hr : 0 < r) : ψ t ^ r ≠ 1 := by
    rw [← map_pow, ← map_one ψ]
    exact ψ.injective.ne (ht r hr)
  have hw' (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      (ψ (ρ i) = ψ t ∧ ψ (w i) = ψ u) ∨ (ψ (ρ i) = ψ u ∧ ψ (w i) = ψ t) := by
    simpa only [ψ.injective.eq_iff] using hw i
  have hv := mix_vertex_zero univ (fun j => φ (X j)) (fun j => ψ (ρ j)) hi.injOn
    (ψ u) (ψ t) ht' (fun j => ψ (w j)) hw' (MvPolynomial.map ψ p)
  rw [← map_vertexMode, he, smul_eq_C_mul, map_mul, MvPolynomial.map_C] at hv
  have hC (a : F) : mixEval univ (fun j => φ (X j)) (fun j => ψ (ρ j)) (ψ t) (C (ψ a)) =
      ψ a := eval_C _
  rw [map_mul, hC, add_comm, ← sub_eq_iff_eq_add] at hv
  rw [map_mul, hc, map_sub, map_one, sub_mul, one_mul, mixImage_eval ρ t p φ ψ hc, hv]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sub, mixImage_scale ρ t p φ ψ hc, mixImage_eval ρ t p φ ψ hc]
  rfl

end
end BCMacdonald.Ward

/-! Mixed hook, Theorem 1(i). The comparison occurs over the fraction
field only for the generic-node identity. Vanishing is polynomial. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem mix_hook_image (ha : AlgebraicIndependent ℚ ![q,t])
    (h m : ℕ) (lam : ℕ → ℕ) (N : ℕ) (hcell : (h,m) ∈ diagramCells lam N)
    (p : MvPolynomial ℕ F)
    (he : vertexMode q⁻¹ t 0 p = vertexEigen q⁻¹ t lam N • p) :
    mixImage (n := h+m) (mixRho h q⁻¹ t) t p = 0 := by
  by_contra hn
  let R := MvPolynomial (Fin (h+m)) F
  let φ := algebraMap R (FractionRing R)
  have hi : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have ht : ∀ r : ℕ, 0 < r → t^r ≠ 1 :=
    fun r hr => (sub_ne_zero.mp (trans_units (ha.transcendental 1) r hr)).symm
  have hw (i : Fin (h+m)) :
      (mixRho h q⁻¹ t i = t ∧ mixRho h t q⁻¹ i = q⁻¹) ∨
      (mixRho h q⁻¹ t i = q⁻¹ ∧ mixRho h t q⁻¹ i = t) := by
    by_cases hj : i.val < h <;> simp [mixRho,hj]
  have hr := mixImage_equation _ _ _ _ ht hw p _ he φ hi
  exact mix_forbidden ha (trans_ne_one (ha.transcendental 0))
    (trans_ne_one (ha.transcendental 1)) h m _ lam N hcell (mix_pivot_eq hi _ _ _ hn _ hr)

theorem monicP_mixImage (ha : AlgebraicIndependent ℚ ![q,t])
    (h m : ℕ) (i : ColShape) (hout : m < i.row h) :
    mixImage (n := h+m) (mixRho h q⁻¹ t) t (monicP ha i) = 0 :=
  mix_hook_image ha h m i.row i.size ((i.cell_iff _ _).mpr hout) _ (monicP_eigen ha i)

theorem mix_hook_eval (ha : AlgebraicIndependent ℚ ![q,t])
    (h m : ℕ) (i : ColShape) (hout : m < i.row h) (a : Fin (h+m) → F) :
    mixEval univ a (mixRho h q⁻¹ t) t (monicP ha i) = 0 := by
  have he := mixImage_eval (n := h+m) (mixRho h q⁻¹ t) t (monicP ha i) (eval a)
    (RingHom.id F) (fun c => eval_C _)
  rw [monicP_mixImage ha h m i hout, map_zero] at he
  simpa [MvPolynomial.map_id] using he.symm

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t : F} {h m : ℕ}

def mixAlphabet (q t : F) (x : Fin h → F) (y : Fin m → F) (j : ℕ) :=
  (∑ i, x i^(j+1)) - ((1-q^(j+1))/(1-t^(j+1))) * ∑ i, y i^(j+1)

theorem mixAlphabet_nodes (hq : q ≠ 0) (ht : Kernel.UnitsAt t)
    (x : Fin h → F) (y : Fin m → F) (j : ℕ) :
    mixPowers univ (Fin.append x (fun i => q*y i)) (mixRho h q⁻¹ t) t (j+1) =
      mixAlphabet q t x y j := by
  rw [mixPowers, Fin.sum_univ_add, mixAlphabet]
  conv_rhs => rw [sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.append_left, mixRho, if_pos (show (Fin.castAdd m i).val < h from i.isLt),
      div_self (ht _ (Nat.succ_pos j)), one_mul]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.append_right, mixRho, if_neg (by simp), mul_pow, inv_pow]
    field_simp [ht _ (Nat.succ_pos j)]
    ring

variable [CharZero F]

theorem mixed_hook_vanishing (ha : AlgebraicIndependent ℚ ![q,t])
    (i : ColShape) (hout : m < i.row h) (x : Fin h → F) (y : Fin m → F) :
    eval (mixAlphabet q t x y) (monicP ha i) = 0 := by
  have he := mix_hook_eval ha h m i hout (Fin.append x (fun j => q*y j))
  unfold mixEval at he
  simp only [mixAlphabet_nodes (q := q) (t := t) (ha.ne_zero 0)
    (trans_units (ha.transcendental 1))] at he
  exact he

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward MvPolynomial

end BCMacdonald.Generic

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {ι F : Type*} [DecidableEq ι] [Field F]

theorem mixWeight_inv (s : Finset ι) (a ρ : ι → F)
    (ha : ∀ i ∈ s, a i ≠ 0) (hρ : ∀ i ∈ s, ρ i ≠ 0)
    {i : ι} (hi : i ∈ s) :
    mixWeight s a ρ i = -(∏ j ∈ s, ρ j) *
      mixWeight s (fun j => (a j)⁻¹) (fun j => (ρ j)⁻¹) i := by
  classical
  have hratio (j : ι) (hj : j ∈ s.erase i) :
      (a i - ρ j*a j)/(a i-a j) = ρ j *
        (((a i)⁻¹ - (ρ j)⁻¹*(a j)⁻¹)/((a i)⁻¹-(a j)⁻¹)) := by
    by_cases heq : a i = a j
    · simp [heq]
    · have hden : a i - a j ≠ 0 := sub_ne_zero.mpr heq
      have hden' : (a i)⁻¹-(a j)⁻¹ ≠ 0 := by
        apply sub_ne_zero.mpr
        exact fun h => heq (inv_inj.mp h)
      have hden_rev : a j - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      field_simp [hden, hden', hden_rev, ha i hi, ha j (mem_erase.mp hj).2,
        hρ j (mem_erase.mp hj).2]
      ring_nf
  have hratprod :
      (∏ j ∈ s.erase i, (a i - ρ j*a j)/(a i-a j)) =
        (∏ j ∈ s.erase i, ρ j) *
          ∏ j ∈ s.erase i, ((a i)⁻¹-(ρ j)⁻¹*(a j)⁻¹)/((a i)⁻¹-(a j)⁻¹) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    exact hratio j hj
  rw [mixWeight, mixWeight, ← mul_prod_erase s ρ hi, hratprod]
  have hρi : ρ i ≠ 0 := hρ i hi
  field_simp [hρi]
  ring

end
end BCMacdonald.Ward

/-! Paired mixed nodes. The same parameter ρ is used on both signs.
All products allow an empty index type. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] {a : κ × Bool → F} {ρ : κ → F} {t : F}

def pairRho (ρ : κ → F) (j : κ × Bool) := ρ j.1

structure MixPairs (a : κ × Bool → F) (ρ : κ → F) (t : F) : Prop where
  inj : Function.Injective a
  pair : ∀ i, ρ i * (a (i,true) * a (i,false)) = t
  t0 : t ≠ 0
  t1 : t ≠ 1
  edge : ∀ i, a i^2 ≠ t

omit [Fintype κ] in
theorem MixPairs.rho_ne (L : MixPairs a ρ t) (i : κ) : ρ i ≠ 0 := by
  intro hi
  exact L.t0 (by rw [← L.pair i, hi, zero_mul])

omit [Fintype κ] in
theorem MixPairs.node_ne (L : MixPairs a ρ t) (j : κ × Bool) : a j ≠ 0 := by
  intro hj
  apply L.t0
  rw [← L.pair j.1]
  rcases j with ⟨i,b⟩
  cases b <;> simp [hj]

theorem pairRho_prod (ρ : κ → F) : (∏ j, pairRho ρ j) = (∏ i, ρ i)^2 := by
  rw [Fintype.prod_prod_type, ← prod_pow]
  simp [pairRho]

theorem mix_inv_power {x y r : F} (h : r * (x*y) = t) (ht : t ≠ 0) (k : ℕ) :
    (x⁻¹)^k - (r⁻¹*x⁻¹)^k = -(t⁻¹)^k * (y^k - (r*y)^k) := by
  have hr : r ≠ 0 := fun hr => ht (by rw [← h, hr, zero_mul])
  have hx : x ≠ 0 := fun hx => ht (by rw [← h, hx, zero_mul, mul_zero])
  have he : x⁻¹ = t⁻¹ * (r*y) := by
    field_simp
    rw [← h]
    ring
  rw [he, mul_left_comm r⁻¹, ← mul_assoc r⁻¹, inv_mul_cancel₀ hr, one_mul, mul_pow, mul_pow]
  ring

theorem mix_origin_driver (L : MixPairs a ρ t) (p : ℕ → F)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r =
      (∑ i, a i^r) - ∑ i, (pairRho ρ i*a i)^r)
    (r : ℕ) (hr : 0 < r) :
    (1-(t⁻¹)^r)*p r = (∑ i, ((a i)⁻¹)^r) - ∑ i, ((pairRho ρ i)⁻¹*(a i)⁻¹)^r := by
  have he : 1-(t⁻¹)^r = -(t⁻¹)^r * (1-t^r) := by
    rw [inv_pow]
    field_simp [L.t0]
    ring
  rw [he, mul_assoc, h r hr, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hi : ρ i * (a (i,false) * a (i,true)) = t := by rw [mul_comm (a _), L.pair]
  simp only [Fintype.sum_bool, pairRho, mix_inv_power (L.pair i) L.t0, mix_inv_power hi L.t0]
  ring

end
end BCMacdonald.Ward

/-! Updating the two members of a pair in opposite directions.
The intermediate list is common to two single-node shifts. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {a : κ × Bool → F} {ρ : κ → F} {t q : F}

def mixOther (j : κ × Bool) : κ × Bool := (j.1,!j.2)

omit [Fintype κ] [DecidableEq κ] in
theorem mixOther_ne (j : κ × Bool) : mixOther j ≠ j := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [mixOther]

def mixChange (a : κ × Bool → F) (q : F) (j : κ × Bool) (w : F) :=
  Function.update (Function.update a j (w*a j)) (mixOther j) (q*(a j)⁻¹)

def mixPoint (a : κ × Bool → F) (ρ : κ → F) (t : F) (k : ℕ) :=
  mixPowers univ a (pairRho ρ) t (k+1)

def mixShifted (x : ℕ → F) (q z : F) (k : ℕ) :=
  deletePair x z k + (q*z⁻¹)^(k+1) + (q⁻¹*z)^(k+1)

omit [Fintype κ] [DecidableEq κ] in
theorem mixChange_partner (L : MixPairs a ρ t) (hq : q ≠ 0) (j : κ × Bool) (w : F)
    (hw : (ρ j.1 = t ∧ w = q⁻¹) ∨ (ρ j.1 = q⁻¹ ∧ w = t)) :
    w*(q*(a j)⁻¹) = a (mixOther j) := by
  have hp : ρ j.1 * (a j * a (mixOther j)) = t := by
    rcases j with ⟨i,b⟩
    cases b
    · change ρ i * (a (i,false)*a (i,true)) = t
      rw [mul_comm (a _), L.pair]
    · exact L.pair i
  have hr : ρ j.1*w = t*q⁻¹ := by
    rcases hw with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
    ring
  apply mul_left_cancel₀ (L.rho_ne j.1)
  apply mul_left_cancel₀ (L.node_ne j)
  calc
    _ = (ρ j.1*w) * q * (a j*(a j)⁻¹) := by ring
    _ = t := by rw [hr, mul_inv_cancel₀ (L.node_ne j), mul_one, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    _ = _ := by rw [← hp]; ring

theorem mixShift_balance (hq : q ≠ 0) (x y : ℕ → F) (z : F)
    (h : replaceLetter x z q⁻¹ = replaceLetter y (q*z⁻¹) q⁻¹) :
    y = mixShifted x q z := by
  funext k
  have hh := congrFun h k
  rw [replaceLetter, replaceLetter, sub_mul, sub_mul, ← mul_pow, ← mul_pow, ← mul_assoc,
    inv_mul_cancel₀ hq, one_mul, one_mul, one_mul] at hh
  rw [mixShifted, deletePair]
  linear_combination -hh

theorem mixChange_eval (L : MixPairs a ρ t) (hq : q ≠ 0)
    (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1) (j : κ × Bool) (w : F)
    (hw : (ρ j.1 = t ∧ w = q⁻¹) ∨ (ρ j.1 = q⁻¹ ∧ w = t)) :
    mixPoint (mixChange a q j w) ρ t = mixShifted (mixPoint a ρ t) q (a j) := by
  apply mixShift_balance hq
  have he := mixPowers_update univ a (pairRho ρ) t ht (mem_univ j) q⁻¹ w hw
  have hf := mixPowers_update univ (mixChange a q j w) (pairRho ρ) t ht
    (mem_univ (mixOther j)) q⁻¹ w hw
  change _ = replaceLetter (mixPoint (mixChange a q j w) ρ t)
    (mixChange a q j w (mixOther j)) q⁻¹ at hf
  have hj : mixChange a q j w (mixOther j) = q*(a j)⁻¹ := Function.update_self ..
  have hb : Function.update (mixChange a q j w) (mixOther j) (a (mixOther j)) =
      Function.update a j (w*a j) := by
    rw [mixChange, Function.update_idem]
    conv_lhs => arg 3; rw [← Function.update_of_ne (mixOther_ne j) (w*a j) a]
    exact Function.update_eq_self _ _
  rw [hj, mixChange_partner L hq j w hw, hb] at hf
  exact he.symm.trans hf

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t : F} {h m : ℕ}

def mixLeft (h m : ℕ) (a : Fin (h+m) × Bool → F) (e : Bool) (i : Fin h) :=
  a (Fin.castAdd m i,e)

def mixRight (h m : ℕ) (a : Fin (h+m) × Bool → F) (q : F) (e : Bool) (i : Fin m) :=
  a (Fin.natAdd h i,e) / q

theorem mix_half (hq : q ≠ 0) (ht : Kernel.UnitsAt t) (h m : ℕ)
    (a : Fin (h+m) × Bool → F) (e : Bool) (j : ℕ) :
    mixPowers univ (fun i => a (i,e)) (mixRho h q⁻¹ t) t (j+1) =
      mixAlphabet q t (mixLeft h m a e) (mixRight h m a q e) j := by
  rw [← mixAlphabet_nodes hq ht]
  have he : Fin.append (mixLeft h m a e) (fun i => q * mixRight h m a q e i) =
      fun i => a (i,e) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right,mixRight,mul_div_cancel₀ _ hq]
  rw [he]

theorem mix_double (hq : q ≠ 0) (ht : Kernel.UnitsAt t) (h m : ℕ)
    (a : Fin (h+m) × Bool → F) :
    mixPoint a (mixRho h q⁻¹ t) t = mixAlphabet q t
      (Fin.append (mixLeft h m a true) (mixLeft h m a false))
      (Fin.append (mixRight h m a q true) (mixRight h m a q false)) := by
  funext j
  have he : mixPoint a (mixRho h q⁻¹ t) t j =
      mixPowers univ (fun i => a (i,true)) (mixRho h q⁻¹ t) t (j+1) +
      mixPowers univ (fun i => a (i,false)) (mixRho h q⁻¹ t) t (j+1) := by
    simp only [mixPoint, mixPowers, Fintype.sum_prod_type, Fintype.sum_bool, pairRho,
      sum_add_distrib]
  rw [he, mix_half hq ht h m a true, mix_half hq ht h m a false]
  unfold mixAlphabet
  rw [Fin.sum_univ_add (a := h) (b := h), Fin.sum_univ_add (a := m) (b := m)]
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem mixRank_prod (h m : ℕ) (u t : F) :
    (∏ i : Fin (h+m), mixRho h u t i) = t^h * u^m := by
  rw [Fin.prod_univ_add]
  simp [mixRho]

end
end BCMacdonald.Ward

/-! A one-parameter deformation that avoids every collision and edge. -/
namespace BCMacdonald.Ward
open Filter Polynomial
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ]

def mixExp (j : κ × Bool) : ℤ :=
  if j.2 then ((Fintype.equivFin κ j.1).val : ℤ)+1 else -((Fintype.equivFin κ j.1).val : ℤ)-1

theorem mixExp_ne (j : κ × Bool) : mixExp j ≠ 0 := by
  unfold mixExp
  split <;> omega

theorem mixExp_inj : Function.Injective (mixExp (κ := κ)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he : Function.Injective (fun i : κ => (Fintype.equivFin κ i).val) :=
    Fin.val_injective.comp (Fintype.equivFin κ).injective
  cases b <;> cases c <;> simp [mixExp] at h ⊢
  all_goals first | exact he (by simpa using h) | omega

def mixCurve (a : κ × Bool → F) (z : F) (j : κ × Bool) := a j * z^(mixExp j)

theorem mix_pow_avoid (x : F) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ z : F in cofinite, z^n ≠ x := by
  have hp : (X^n-C x : Polynomial F) ≠ 0 := by
    intro he
    have hc := congrArg (fun p : Polynomial F => p.coeff n) he
    simp [coeff_X_pow, coeff_C,hn.ne'] at hc
  rw [eventually_cofinite]
  simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOf_isRoot hp

theorem mix_zpow_avoid (x : F) (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ z : F in cofinite, z^n ≠ x := by
  cases n with
  | ofNat n =>
    simpa using mix_pow_avoid x n (Nat.pos_of_ne_zero (by simpa using hn))
  | negSucc n =>
    filter_upwards [mix_pow_avoid x⁻¹ (n+1) (Nat.succ_pos n)] with z hz
    rw [zpow_negSucc]
    exact fun e => hz (inv_eq_iff_eq_inv.mp e)

theorem mix_curve_inj (a : κ × Bool → F) (ha : ∀ i, a i ≠ 0) :
    ∀ᶠ z : F in cofinite, Function.Injective (mixCurve a z) := by
  unfold Function.Injective
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hn := sub_ne_zero.mpr (mixExp_inj.ne hij)
  filter_upwards [eventually_cofinite_ne 0, mix_zpow_avoid (a j / a i) _ hn] with z hz he
  intro hc
  apply (he _).elim
  rw [zpow_sub₀ hz, div_eq_div_iff (zpow_ne_zero _ hz) (ha i), mul_comm _ (a i)]
  exact hc

theorem mix_curve_edge (a : κ × Bool → F) (ha : ∀ i, a i ≠ 0) (t : F) :
    ∀ᶠ z : F in cofinite, ∀ i, mixCurve a z i ^ 2 ≠ t := by
  refine eventually_all.mpr fun i => ?_
  have hn := mixExp_ne i
  filter_upwards [mix_zpow_avoid (t/a i^2) (mixExp i*2) (by omega)] with z hz
  intro he
  apply hz
  rw [zpow_mul, zpow_ofNat, eq_div_iff (pow_ne_zero _ (ha i)), mul_comm]
  simpa [mixCurve, mul_pow] using he

end
end BCMacdonald.Ward

/-! Reduction of the cleared interpolation identity in F[z]/(z²−t).
This algebra need not be a field. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] {a : κ × Bool → F} {ρ : κ → F} {t : F}

abbrev mixC (t : F) := algebraMap F (QuadraticAlgebra F t 0)
def mixZ (t : F) : QuadraticAlgebra F t 0 := ⟨0,1⟩

theorem mixZ_sq (t : F) : mixZ t ^ 2 = mixC t t := by
  ext <;> simp [pow_two, mixZ, mixC]

theorem mixZ_pair (x y r : F) (h : r * (x*y) = t) :
    (mixZ t - mixC t (r*x)) * (mixZ t - mixC t (r*y)) =
      mixC t r * ((mixZ t - mixC t x)*(mixZ t - mixC t y)) := by
  have he : mixC t r * (mixC t x * mixC t y) = mixZ t ^ 2 := by
    rw [← map_mul, ← map_mul, h, mixZ_sq]
  rw [map_mul, map_mul]
  linear_combination (mixC t r - 1) * he

theorem mixZ_product (L : MixPairs a ρ t) :
    (∏ j, (mixZ t - mixC t (pairRho ρ j*a j))) =
      mixC t (∏ i, ρ i) * ∏ j, (mixZ t - mixC t (a j)) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool, Fintype.prod_bool]
  exact mixZ_pair _ _ _ (L.pair i)

def mixZinv (t x : F) := mixC t ((t-x^2)⁻¹) * (mixZ t + mixC t x)

theorem mixZinv_mul {x : F} (h : x^2 ≠ t) :
    mixZinv t x * (mixZ t - mixC t x) = 1 := by
  rw [mixZinv, mul_assoc, ← sq_sub_sq, mixZ_sq, ← map_pow, ← map_sub, ← map_mul,
    inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one]

variable [DecidableEq κ]

theorem mixZ_partial (L : MixPairs a ρ t) :
    mixC t (∏ i, ρ i) - 1 =
      ∑ j, mixC t (a j * mixWeight univ a (pairRho ρ) j) * mixZinv t (a j) := by
  let z := mixZ t
  let f := Polynomial.eval₂RingHom (mixC t) z
  have he := congrArg f (mix_fraction_poly univ a (pairRho ρ) L.inj.injOn)
  simp only [map_sub, map_prod, map_sum, map_mul, f, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C, z] at he
  simp only [← map_mul] at he
  rw [mixZ_product L, ← sub_one_mul] at he
  let v := fun j => mixZinv t (a j)
  let d := fun j => mixZ t - mixC t (a j)
  have hc (s : Finset (κ × Bool)) : (∏ j ∈ s, v j) * (∏ j ∈ s, d j) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => mixZinv_mul (L.edge j)
  have hg := congrArg (fun x => (∏ j, v j) * x) he
  dsimp only at hg
  rw [mul_left_comm, hc, mul_one, mul_sum] at hg
  rw [hg]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ v (mem_univ j), mul_left_comm, mul_assoc (v j), hc, mul_one]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {a : κ × Bool → F} {ρ : κ → F} {t : F}

theorem mixZ_parts (t c x : F) :
    mixC t (x*c) * mixZinv t x =
      -(mixC t (c*x^2/(x^2-t)) + mixC t (c*x/(x^2-t)) * mixZ t) := by
  rw [mixZinv, ← mul_assoc, ← map_mul, mul_add, ← map_mul, ← neg_sub (x^2) t, inv_neg]
  simp only [div_eq_mul_inv, mul_neg, neg_mul, map_neg]
  rw [show x*c*(x^2-t)⁻¹*x = c*x^2*(x^2-t)⁻¹ by ring, mul_comm x c]
  ring

theorem mixZ_extract (t T x y : F)
    (he : mixC t T - 1 = -(mixC t x + mixC t y * mixZ t)) :
    x = 1 - T ∧ y = 0 := by
  have hr := congrArg QuadraticAlgebra.re he
  have hi := congrArg QuadraticAlgebra.im he
  simp [mixC, mixZ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hr hi
  exact ⟨by linear_combination hr,hi⟩

theorem mixZ_initial (L : MixPairs a ρ t) :
    (∑ j, mixWeight univ a (pairRho ρ) j * a j^2/(a j^2-t)) = 1 - ∏ i, ρ i ∧
    (∑ j, mixWeight univ a (pairRho ρ) j * a j/(a j^2-t)) = 0 := by
  have he := mixZ_partial L
  simp only [mixZ_parts, sum_neg_distrib, sum_add_distrib, ← sum_mul, ← map_sum] at he
  exact mixZ_extract _ _ _ _ he

end
end BCMacdonald.Ward
