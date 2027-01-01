import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Proof.Containment

namespace BCMacdonald.Ward
open Finset

def diagramCells (d : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion fun i => (Finset.range (d i)).image fun j => (i,j)

theorem mem_diagramCells {d : ℕ → ℕ} {n i j : ℕ} :
    (i,j) ∈ diagramCells d n ↔ i<n ∧ j<d i := by
  simp [diagramCells]

theorem diagram_reflection_iff {d : ℕ → ℕ} {n I J : ℕ} (hd : Antitone d)
    (hne : (0,0) ∈ diagramCells d n) :
    (∀ x ∈ diagramCells d n, ∃ y ∈ diagramCells d n,
      x.1+y.1=I ∧ x.2+y.2=J) ↔
      diagramCells d n = Finset.range (I+1) ×ˢ Finset.range (J+1) := by
  constructor
  · intro h
    obtain ⟨y, hy, hxyI, hxyJ⟩ := h (0,0) hne
    have hymem := (mem_diagramCells).1 hy
    have hyI : y.1 = I := by omega
    have hyJ : y.2 = J := by omega
    have hI : I < n := by simpa [hyI] using hymem.1
    have hJ : J < d I := by simpa [hyI, hyJ] using hymem.2
    ext ⟨i,j⟩
    rw [mem_diagramCells, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · intro hij
      obtain ⟨y, hy, hxi, hxj⟩ := h (i,j) ((mem_diagramCells).2 hij)
      exact ⟨by omega, by omega⟩
    · rintro ⟨hi,hj⟩
      have hdi : d I ≤ d i := hd (by omega)
      have hJdi : J < d i := lt_of_lt_of_le hJ hdi
      exact ⟨by omega, lt_of_le_of_lt (by omega) hJdi⟩
  · intro hrect x hx
    have hxrect : x ∈ Finset.range (I+1) ×ˢ Finset.range (J+1) := by
      rw [← hrect]
      exact hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxrect
    obtain ⟨hi,hj⟩ := hxrect
    refine ⟨(I-x.1,J-x.2), ?_, ?_, ?_⟩
    · rw [hrect, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · omega
    · omega

end BCMacdonald.Ward

/-! Independence of two-variable Laurent monomials. Clear a common
power of each variable on the finite support before taking coefficients. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F]

def boxMon (q t : F) (p : ℤ × ℤ) := q ^ p.1 * t ^ p.2

def offsetExp (a b : ℤ) (p : ℤ × ℤ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (p.1+a).toNat + Finsupp.single 1 (p.2+b).toNat

theorem offsetExp_inj {S : Finset (ℤ × ℤ)} {a b : ℤ}
    (ha : ∀ p ∈ S, 0 ≤ p.1+a) (hb : ∀ p ∈ S, 0 ≤ p.2+b) :
    Set.InjOn (offsetExp a b) S := by
  intro x hx y hy he
  have h0 := DFunLike.congr_fun he 0
  have h1 := DFunLike.congr_fun he 1
  simp [offsetExp] at h0 h1
  have := ha x hx
  have := ha y hy
  have := hb x hx
  have := hb y hy
  ext <;> omega

theorem boxMon_independent {q t : F} (h : AlgebraicIndependent ℚ ![q,t]) :
    LinearIndependent ℚ (boxMon q t) := by
  classical
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  rw [linearIndependent_iff']
  intro S g hg x hx
  let a := -(S.inf' ⟨x,hx⟩ Prod.fst)
  let b := -(S.inf' ⟨x,hx⟩ Prod.snd)
  have ha (p) (hp : p ∈ S) : 0 ≤ p.1+a := by
    exact sub_nonneg.mpr (Finset.inf'_le Prod.fst hp)
  have hb (p) (hp : p ∈ S) : 0 ≤ p.2+b := by
    exact sub_nonneg.mpr (Finset.inf'_le Prod.snd hp)
  have he (p) (hp : p ∈ S) : aeval ![q,t]
      (monomial (offsetExp a b p) (g p)) =
        (g p • boxMon q t p) * (q^a*t^b) := by
    rw [offsetExp, monomial_add_single, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      boxMon,Algebra.smul_def]
    rw [← zpow_natCast, ← zpow_natCast t, Int.toNat_of_nonneg (ha p hp),
      Int.toNat_of_nonneg (hb p hp), zpow_add₀ hq, zpow_add₀ ht]
    ac_rfl
  have hz : (∑ p ∈ S, monomial (offsetExp a b p) (g p)) = (0 : MvPolynomial (Fin 2) ℚ) := by
    apply algebraicIndependent_iff_injective_aeval.mp h
    rw [map_zero,map_sum,sum_congr rfl he,← sum_mul,hg,zero_mul]
  have hc := congrArg (coeff (offsetExp a b x)) hz
  rw [coeff_sum, sum_eq_single_of_mem x hx, coeff_monomial, if_pos rfl, coeff_zero] at hc
  · exact hc
  · intro p hp hpx
    rw [coeff_monomial,if_neg]
    exact fun he => hpx (offsetExp_inj ha hb hp hx he)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

private def supportFinsupp {α : Type*} (S : Finset α) : α →₀ ℚ :=
  ∑ x ∈ S, Finsupp.single x 1

private theorem linearCombination_support {F : Type*} [Field F] [Algebra ℚ F]
    {v : ℤ × ℤ → F} (S : Finset (ℤ × ℤ)) :
    (Finsupp.linearCombination ℚ v) (supportFinsupp S) = ∑ x ∈ S, v x := by
  classical
  simp [supportFinsupp, Finsupp.linearCombination_apply]

theorem sum_support_eq {F : Type*} [Field F] [Algebra ℚ F] {v : ℤ × ℤ → F}
    (hv : LinearIndependent ℚ v) {S T : Finset (ℤ × ℤ)} :
    (∑ x ∈ S, v x) = (∑ x ∈ T, v x) ↔ S = T := by
  constructor
  · intro h
    have hinj := hv.finsuppLinearCombination_injective
    have heq : supportFinsupp S = supportFinsupp T := hinj (by
      rw [linearCombination_support, linearCombination_support, h])
    apply Finset.ext
    intro x
    have hx := congrArg (fun f : (ℤ × ℤ) →₀ ℚ => f x) heq
    change supportFinsupp S x = supportFinsupp T x at hx
    simp [supportFinsupp, Finsupp.finset_sum_apply, Finsupp.single_apply] at hx ⊢
    by_cases hxs : x ∈ S <;> by_cases hxt : x ∈ T <;> simp_all
  · rintro rfl
    rfl

theorem sum_support_ne {F : Type*} [Field F] [Algebra ℚ F] {v : ℤ × ℤ → F}
    (hv : LinearIndependent ℚ v) {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    (∑ x ∈ S, v x) ≠ 0 := by
  intro h
  have hinj := hv.finsuppLinearCombination_injective
  have hz : supportFinsupp S = 0 := hinj (by
    rw [linearCombination_support, h]
    simp)
  obtain ⟨x,hx⟩ := hS
  have hx0 := congrArg (fun f : (ℤ × ℤ) →₀ ℚ => f x) hz
  change supportFinsupp S x = 0 at hx0
  have hval : supportFinsupp S x = 1 := by
    simp [supportFinsupp, Finsupp.finset_sum_apply, Finsupp.single_apply, hx]
  rw [hval] at hx0
  exact one_ne_zero hx0

end
end BCMacdonald.Ward

/-! Zero-based coordinates. At Ω = q⁻ᴶ tᴵ the two sets of
exponents agree exactly for the rectangle with corner (I,J). -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

def boxPlus (x : ℕ × ℕ) : ℤ × ℤ := (-(x.2 : ℤ), x.1)
def boxMinus (I J : ℕ) (x : ℕ × ℕ) : ℤ × ℤ := ((x.2 : ℤ) - J, (I : ℤ) - x.1)

theorem boxPlus_inj : Function.Injective boxPlus := by
  intro x y he
  simp [boxPlus] at he
  exact Prod.ext he.2 he.1

theorem boxMinus_inj (I J : ℕ) : Function.Injective (boxMinus I J) := by
  intro x y he
  simp [boxMinus] at he
  exact Prod.ext he.2 he.1

theorem boxSupport_iff (S : Finset (ℕ × ℕ)) (I J : ℕ) :
    S.image boxPlus = S.image (boxMinus I J) ↔
      ∀ x ∈ S, ∃ y ∈ S, x.1+y.1=I ∧ x.2+y.2=J := by
  constructor
  · intro he x hx
    obtain ⟨y,hy,hxy⟩ := mem_image.mp (he ▸ mem_image_of_mem boxPlus hx :
      boxPlus x ∈ S.image (boxMinus I J))
    simp only [boxPlus,boxMinus,Prod.mk.injEq] at hxy
    exact ⟨y,hy,by omega,by omega⟩
  · intro h
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,h1,h2⟩ := h x hx
      exact mem_image.mpr ⟨y,hy,Prod.ext (by simp only [boxMinus,boxPlus]; omega)
        (by simp only [boxMinus,boxPlus]; omega)⟩
    · rw [card_image_of_injective _ (boxMinus_inj I J), card_image_of_injective _ boxPlus_inj]

variable {F : Type*} [Field F] {q t : F}

theorem diagram_sum (d : ℕ → ℕ) (n : ℕ) (f : ℕ × ℕ → F) :
    ∑ x ∈ diagramCells d n, f x = ∑ i ∈ range n, ∑ j ∈ range (d i), f (i,j) := by
  unfold diagramCells
  rw [sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    exact sum_image (fun x _ y _ he => (Prod.mk.inj he).2)
  · intro i _ j _ hij
    simp [Finset.disjoint_left,hij.symm]

theorem boxMon_plus (q t : F) (x : ℕ × ℕ) :
    boxMon q t (boxPlus x) = (q^x.2 * (t⁻¹)^x.1)⁻¹ := by
  simp [boxMon,boxPlus,mul_comm]

theorem boxMon_minus (hq : q ≠ 0) (ht : t ≠ 0) (I J : ℕ) (x : ℕ × ℕ) :
    boxMon q t (boxMinus I J x) = ((q^J)⁻¹*t^I) * (q^x.2 * (t⁻¹)^x.1) := by
  simp only [boxMon,boxMinus,zpow_sub₀ hq,zpow_sub₀ ht,zpow_natCast,inv_pow,div_eq_mul_inv]
  ring

def boxFactor (q t : F) := (1-t)*(1-q)/q

theorem boxFactor_ne (hq : q ≠ 0) (hq1 : q ≠ 1) (ht1 : t ≠ 1) :
    boxFactor q t ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht1.symm) (sub_ne_zero.mpr hq1.symm)) hq

theorem boxEigen_sum (q t Ω : F) (d : ℕ → ℕ) (n : ℕ) :
    boxEigen q t Ω d n = boxFactor q t *
      ((∑ x ∈ diagramCells d n, (q^x.2 * (t⁻¹)^x.1)⁻¹) -
        Ω * ∑ x ∈ diagramCells d n, q^x.2 * (t⁻¹)^x.1) := by
  simp only [boxEigen,boxFactor,diagram_sum,Finset.mul_sum,sum_sub_distrib]

theorem boxEigen_resonance [Algebra ℚ F] (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) {d : ℕ → ℕ} {n : ℕ}
    (hd : Antitone d) (hne : (0,0) ∈ diagramCells d n) (I J : ℕ) :
    boxEigen q t ((q^J)⁻¹*t^I) d n = 0 ↔
      diagramCells d n = range (I+1) ×ˢ range (J+1) := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  rw [boxEigen_sum,mul_eq_zero,or_iff_right (boxFactor_ne hq hq1 ht1), sub_eq_zero,
    ← diagram_reflection_iff hd hne, ← boxSupport_iff,
    ← sum_support_eq (boxMon_independent h),sum_image boxPlus_inj.injOn,
    sum_image (boxMinus_inj I J).injOn]
  simp only [boxMon_plus, boxMon_minus hq ht, Finset.mul_sum]

end
end BCMacdonald.Ward

/-! The diagonal has exactly one simple zero as a function of Ω.
For generic boundaries the diagonal condition is automatic once
Ω lies outside a subfield containing the independent q,t. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F] {q t Ω : F} {d : ℕ → ℕ} {n : ℕ}

def cellWeightSum (q t : F) (d : ℕ → ℕ) (n : ℕ) :=
  ∑ x ∈ diagramCells d n, q^x.2 * (t⁻¹)^x.1

theorem cellWeightSum_ne (h : AlgebraicIndependent ℚ ![q,t])
    (hne : (diagramCells d n).Nonempty) : cellWeightSum q t d n ≠ 0 := by
  have he := sum_support_ne (boxMon_independent h) (hne.image (boxMinus 0 0))
  rw [sum_image (boxMinus_inj 0 0).injOn] at he
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  simpa only [cellWeightSum,boxMon_minus hq ht,pow_zero,inv_one,one_mul] using he

def diagRoot (q t : F) (d : ℕ → ℕ) (n : ℕ) :=
  (∑ x ∈ diagramCells d n, (q^x.2 * (t⁻¹)^x.1)⁻¹) / cellWeightSum q t d n

theorem boxEigen_linear (h : AlgebraicIndependent ℚ ![q,t])
    (hne : (diagramCells d n).Nonempty) (Ω : F) :
    boxEigen q t Ω d n =
      (boxFactor q t * cellWeightSum q t d n) * (diagRoot q t d n - Ω) := by
  have hh := cellWeightSum_ne h hne
  rw [boxEigen_sum,diagRoot,mul_assoc,mul_sub (cellWeightSum q t d n),
    mul_div_cancel₀ _ hh,mul_comm (cellWeightSum q t d n) Ω]
  rfl

theorem boxEigen_zero_iff (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hne : (diagramCells d n).Nonempty) :
    boxEigen q t Ω d n = 0 ↔ diagRoot q t d n = Ω := by
  have hc := mul_ne_zero (boxFactor_ne (q := q) (h.ne_zero 0) hq1 ht1) (cellWeightSum_ne h hne)
  rw [boxEigen_linear h hne, mul_eq_zero, or_iff_right hc, sub_eq_zero]

omit [Algebra ℚ F] in
theorem diagRoot_mem {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K) (d : ℕ → ℕ) (n : ℕ) :
    diagRoot q t d n ∈ K := by
  have hw (x : ℕ × ℕ) : q^x.2 * (t⁻¹)^x.1 ∈ K :=
    K.mul_mem (K.pow_mem hqK _) (K.pow_mem (K.inv_mem htK) _)
  exact K.div_mem (K.sum_mem fun x _ => K.inv_mem (hw x)) (K.sum_mem fun x _ => hw x)

theorem boxEigen_generic (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K) (hΩ : Ω ∉ K)
    (hne : (diagramCells d n).Nonempty) : boxEigen q t Ω d n ≠ 0 := by
  intro he
  rw [← (boxEigen_zero_iff h hq1 ht1 hne).mp he] at hΩ
  exact hΩ (diagRoot_mem hqK htK d n)

end
end BCMacdonald.Ward
