import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Proof.Cauchy

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F}

def crossZ (t s : F) (m : ℕ) : MvPolynomial ℕ F :=
  ∑ a ∈ range (m+1), C (s^a) * vertexA t⁻¹ a * vertexA t (m-a)

omit [CharZero F] in
theorem crossZ_zero (t s : F) : crossZ t s 0 = 1 := by
  simp [crossZ, vertexA_zero]

theorem vertexA_negative_input (ht : t ≠ 0) (x : ℕ → F) (a : ℕ) :
    eval (-x) (vertexA t a) = t^a * eval x (vertexA t⁻¹ a) := by
  rw [← vertexA_weight t⁻¹ a x t, eval_vertexA, eval_vertexA, dualRow, dualRow]
  have he : Alphabet.omegaMap t 0 (-x) =
      Alphabet.omegaMap t⁻¹ 0 (fun k : ℕ => t^(k+1)*x k) := by
    funext k
    simp only [Alphabet.omegaMap, Shifts.scale, zero_pow (Nat.succ_ne_zero k), sub_zero,
      div_one, Pi.neg_apply, inv_pow]
    have hn := pow_ne_zero (k+1) ht
    field_simp
    ring
  rw [he]

theorem crossZ_cancel (ht : t ≠ 0) (m : ℕ) : crossZ t t m = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, crossZ_zero]
  rw [if_neg hm]
  apply MvPolynomial.funext
  intro x
  have he : eval ((-x)+x) (vertexA t m) = 0 := by
    have hh := vertexA_weight t m x 0
    simpa [zero_pow hm] using hh
  rw [eval_vertexA, Kernel.dualRow_add] at he
  rw [crossZ, map_sum, map_zero, ← he]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, eval_C, ← vertexA_negative_input ht, eval_vertexA, eval_vertexA]

def zFactor (t s : F) (k n : ℕ) :=
  if k ≤ n then crossZ t s (n-k) else 0

omit [CharZero F] in
theorem zFactor_range (t s : F) (k n : ℕ) :
    zFactor t s k n = ∑ a ∈ range (n+1), C (s^a) * vertexA t⁻¹ a * modeFactor t k (n-a) := by
  by_cases hk : k ≤ n
  · rw [zFactor, if_pos hk, crossZ]
    trans ∑ a ∈ range (n-k+1), C (s^a) * vertexA t⁻¹ a * modeFactor t k (n-a)
    · refine sum_congr rfl fun a ha => ?_
      have := mem_range.mp ha
      rw [modeFactor, if_pos (by omega : k ≤ n-a), Nat.sub_right_comm]
    · refine sum_subset (range_mono (by omega)) fun a hmem ha => ?_
      have := mem_range.mp hmem
      have := mt mem_range.mpr ha
      simp [modeFactor, show ¬k ≤ n-a by omega]
  · have hh (a : ℕ) : ¬k ≤ n-a := by omega
    simp [zFactor,hk,modeFactor,hh]

theorem zFactor_cancel (ht : t ≠ 0) (k n : ℕ) :
    zFactor t t k n = if k = n then 1 else 0 := by
  unfold zFactor
  rw [crossZ_cancel ht]
  split_ifs <;> first | rfl | omega

end
end BCMacdonald.Ward

/-! On i+j fixed, reflect the reverse summation. Keeping the two
cutoffs in the product handles j<k without negative subscripts. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem orderedFactor_range (u t v : F) (l k i j : ℕ) :
    orderedFactor u t v l k i j =
      ∑ a ∈ range (i+j+1), C (if i ≤ a then crossCoeff u v (a-i) else 0) *
        modeFactor t l a * modeFactor v k (i+j-a) := by
  rw [Nat.add_assoc i j 1, sum_range_add]
  rw [sum_eq_zero (s := range i), zero_add]
  · refine sum_congr rfl fun h _ => ?_
    rw [if_pos (by omega : i ≤ i+h), Nat.add_sub_cancel_left,
      show i+j-(i+h) = j-h by omega]
  · intro a ha
    rw [if_neg (not_le.mpr (mem_range.mp ha)), map_zero, zero_mul, zero_mul]

theorem orderedFactor_rev (u t v : F) (l k i j : ℕ) :
    orderedFactor u v t k l j i =
      ∑ a ∈ range (i+j+1), C (if a ≤ i then crossCoeff u t (i-a) else 0) *
        modeFactor t l a * modeFactor v k (i+j-a) := by
  rw [orderedFactor_range, Nat.add_comm j i, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.mp ha
  rw [Nat.add_sub_cancel, show i+j-(i+j-a) = a by omega,
    show i+j-a-j = i-a by omega, mul_right_comm]
  by_cases h : a ≤ i
  · rw [if_pos h, if_pos (by omega : j ≤ i+j-a)]
  · rw [if_neg h, if_neg (by omega : ¬ j ≤ i+j-a)]

theorem orderedFactor_sub (q t : F) (k i j : ℕ) :
    orderedFactor q t⁻¹ t 0 k i j - orderedFactor q⁻¹ t t⁻¹ k 0 j i =
      ∑ a ∈ range (i+j+1), C (signedCross q t a i) * vertexA t⁻¹ a * modeFactor t k (i+j-a) := by
  rw [orderedFactor_range, orderedFactor_rev q⁻¹ t⁻¹ t 0 k i j, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [signedCross, map_sub, sub_mul, sub_mul, show modeFactor t⁻¹ 0 a = vertexA t⁻¹ a by
    simp [modeFactor]]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {q t : F}

theorem orderedFactor_gap (hq : q ≠ 0) (ht : t ≠ 0) (k i j : ℕ) :
    C (t-q) * (orderedFactor q t⁻¹ t 0 k i j - orderedFactor q⁻¹ t t⁻¹ k 0 j i) =
      C ((1-q)*(1-t)) * (C ((q⁻¹)^i) * zFactor t q k (i+j) -
        C ((t⁻¹)^i) * zFactor t t k (i+j)) := by
  rw [orderedFactor_sub, zFactor_range, zFactor_range, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, signedCross_cleared hq ht]
  simp only [map_mul, map_sub]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {ι : Type*} {t : F}

def zExtract (t s : F) (k : ℕ) (p : Polynomial (MvPolynomial ℕ F)) :=
  p.sum fun j c => zFactor t s k j * c

theorem zExtract_add (t s : F) (k : ℕ) (p r : Polynomial (MvPolynomial ℕ F)) :
    zExtract t s k (p+r) = zExtract t s k p + zExtract t s k r := by
  rw [zExtract, zExtract, zExtract]
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp)
    (fun j a b => by simp [mul_add])

theorem zExtract_sum (t s : F) (k : ℕ) (S : Finset ι)
    (p : ι → Polynomial (MvPolynomial ℕ F)) :
    zExtract t s k (∑ i ∈ S, p i) = ∑ i ∈ S, zExtract t s k (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zExtract]
  | insert i S hi ih => rw [sum_insert hi, zExtract_add, ih, sum_insert hi]

theorem zExtract_monomial (t s : F) (k i : ℕ) (a : MvPolynomial ℕ F) :
    zExtract t s k (Polynomial.C a * Polynomial.X^i) = zFactor t s k i * a := by
  rw [zExtract, Polynomial.C_mul_X_pow_eq_monomial]
  simp [Polynomial.sum_monomial_index]

theorem zExtract_constant (t s : F) (k : ℕ) (b : MvPolynomial ℕ F) :
    zExtract t s k (Polynomial.C b) = if k = 0 then b else 0 := by
  simpa [zFactor, crossZ_zero, ite_mul] using zExtract_monomial t s k 0 b

theorem zExtract_cancel [CharZero F] (ht : t ≠ 0) (k : ℕ) (p : Polynomial (MvPolynomial ℕ F)) :
    zExtract t t k p = p.coeff k := by
  rw [zExtract, Polynomial.sum_over_range' _ (fun _ => mul_zero _) (p.natDegree+k+1) (by omega)]
  simp [zFactor_cancel ht, ite_mul, show k < p.natDegree+k+1 by omega]

end
end BCMacdonald.Ward

/-! Finite coefficient proof of the type A commutators.
The two evaluations of the joined shift require no infinite series. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem bracket_cleared (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1) (k : ℕ)
    (f : MvPolynomial ℕ F) :
    C (t-q) * opBracket (vertexLinear q t⁻¹ 0) (vertexLinear q⁻¹ t k) f =
      C ((1-q)*(1-t)) * (zExtract t q k (joinedShift q q f) -
        zExtract t t k (joinedShift q t f)) := by
  let N := (vertexShift q f).natDegree + (vertexShift q⁻¹ f).natDegree + 1
  have hu : (vertexShift q f).natDegree < N := by unfold N; omega
  have hw : (vertexShift q⁻¹ f).natDegree < N := by unfold N; omega
  rw [bracket_sum q ht h1 k f hu hw, joinedShift_sum q q f hu hw,
    joinedShift_sum q t f hu hw]
  simp only [zExtract_sum, zExtract_monomial, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, orderedFactor_gap hq ht]
  ring

theorem bracket_eval (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1) (k : ℕ)
    (f : MvPolynomial ℕ F) :
    C (t-q) * opBracket (vertexLinear q t⁻¹ 0) (vertexLinear q⁻¹ t k) f =
      C ((1-q)*(1-t)) * ((if k = 0 then f else 0) - (joinedShift q t f).coeff k) := by
  rw [bracket_cleared hq ht h1, joinedShift_cancel hq, zExtract_constant, zExtract_cancel ht]

theorem vertexRelations_ne (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (htq : t ≠ q) : VertexRelations q t := by
  have hc : (C (t-q) : MvPolynomial ℕ F) ≠ 0 := C_ne_zero.mpr (sub_ne_zero.mpr htq)
  apply vertexRelations_of_modes hq ht
  · intro f
    apply mul_left_cancel₀ hc
    rw [bracket_eval hq ht h1, joinedShift_zero, if_pos rfl, sub_self, mul_zero, mul_zero]
  · intro f
    apply mul_left_cancel₀ hc
    rw [bracket_eval hq ht h1, joinedShift_one, if_neg one_ne_zero, zero_sub, smul_eq_C_mul,
      ← neg_mul, ← map_neg, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have he : (1-q)*(1-t)*(-((q-1)*t⁻¹+(q⁻¹-1))) = (t-q)*((t-1)*(q-1)^2/(t*q)) := by
      field_simp
      ring
    rw [he]

theorem vertexRelations_generic (h : AlgebraicIndependent ℚ ![q,t]) (ht1 : t ≠ 1) :
    VertexRelations q t :=
  vertexRelations_ne (h.ne_zero 0) (h.ne_zero 1) ht1 (fun he =>
    one_ne_zero (h.injective (show ![q,t] (1 : Fin 2) = ![q,t] (0 : Fin 2) from he)))

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t s : F} {K : Subfield F}

theorem trans_powers_inj (hs : Transcendental ℚ s) :
    Function.Injective (fun n : ℕ => s^n) := by
  intro i j h
  have he : Polynomial.aeval s ((Polynomial.X : Polynomial ℚ)^i) =
      Polynomial.aeval s ((Polynomial.X : Polynomial ℚ)^j) := by
    simpa only [map_pow, Polynomial.aeval_X] using h
  have hd := congrArg Polynomial.natDegree (transcendental_iff_injective.mp hs he)
  simpa only [Polynomial.natDegree_X_pow] using hd

theorem trans_ne_one (hs : Transcendental ℚ s) : s ≠ 1 :=
  fun he => one_ne_zero (trans_powers_inj hs (show s^1 = s^0 by rw [pow_one, pow_zero, he]))

theorem typeA_relations (h : AlgebraicIndependent ℚ ![q,t]) : VertexRelations q t :=
  vertexRelations_generic h (trans_ne_one (h.transcendental 1))

theorem typeA_inversion (h : AlgebraicIndependent ℚ ![q,t])
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d)
    (φ : F →+* F) (hq : φ q = q⁻¹) (ht : φ t = t⁻¹) (d : ℕ →₀ ℕ) :
    MvPolynomial.map φ (P d) = P d :=
  monic_basis_inversion h (trans_ne_one (h.transcendental 0)) (trans_ne_one (h.transcendental 1))
    (typeA_relations h).commute hp he φ hq ht d

variable [DecidableEq F]

theorem typeA_records
    (h : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) :
    ∃ (P : Module.Basis ColShape F (MvPolynomial ℕ F))
      (B : Module.Basis ColShape K (MvPolynomial ℕ K)),
      P 0 = 1 ∧ (∀ d, P d - columnBasis F d.mult ∈ colLower F d.mult) ∧
      (∀ d, MvPolynomial.map K.subtype (B d) = P d) ∧
      VertexData P ColShape.size ColShape.row ColShape.size q⁻¹ t ∧
      VertexData P ColShape.size ColShape.row ColShape.size q t⁻¹ :=
  (typeA_relations h).typeA h (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1)) hqK htK

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q : F}

theorem trans_units (hq : Transcendental ℚ q) : Kernel.UnitsAt q := by
  intro n hn
  exact sub_ne_zero.mpr (trans_ne_one (hq.pow hn)).symm

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}
    {P : Module.Basis ColShape F (MvPolynomial ℕ F)}

theorem typeA_cauchy (h : AlgebraicIndependent ℚ ![q,t])
    (hp : ∀ i, P i - columnBasis F i.mult ∈ colLower F i.mult)
    (he : ∀ i, vertexMode q⁻¹ t 0 (P i) = colEigen q⁻¹ t i.mult • P i) : CauchyDual q t P := by
  have hq : Transcendental ℚ q := h.transcendental 0
  have ht : Transcendental ℚ t := h.transcendental 1
  exact cauchy_of_spectrum (e := colEigen q⁻¹ t) (P := P) (t := t) (seed_ne hq) (trans_units hq) (trans_units ht)
    (trans_powers_inj hq) (fun i => colMonic_weight (hp i)) he
    (colEigen_injective h (trans_ne_one hq) (trans_ne_one ht))

end
end BCMacdonald.Ward

/-! Inverting q,t scales the kernel in degree n by (q/t)^n.
It therefore scales the norm coefficient by the same factor. -/
namespace BCMacdonald.Ward
open MvPolynomial Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem kernelBase_inversion (hq : q ≠ 0) (ht : t ≠ 0) (hu : Kernel.UnitsAt q)
    (n : ℕ) : kernelBase q⁻¹ t⁻¹ n = (q/t)^n • kernelBase q t n := by
  apply MvPolynomial.funext
  intro x
  have hw := kernelBase_weight q t n 1 x (q/t)
  rw [eval_pairArg, mul_one, eval_pairArg, mul_one] at hw
  rw [smul_eq_C_mul, map_mul, eval_C, ← hw, eval_kernelBase, eval_kernelBase, dualRow, dualRow]
  congr 1
  funext j
  simp only [Alphabet.omegaMap, Shifts.scale, inv_pow, div_pow]
  have hq' := pow_ne_zero (j+1) hq
  have ht' := pow_ne_zero (j+1) ht
  have h1 := hu (j+1) (Nat.succ_pos j)
  have hi (a : F) (ha : a ≠ 0) : 1 - a⁻¹ = -(1-a)/a := by field_simp; ring
  rw [hi _ hq', hi _ ht']
  field_simp

theorem cauchyNorm_inversion (hq : q ≠ 0) (ht : t ≠ 0) (hu : Kernel.UnitsAt q)
    (P : Module.Basis ColShape F (MvPolynomial ℕ F))
    (φ : F →+* F) (hp : ∀ i, MvPolynomial.map φ (P i) = P i)
    (hq' : φ q = q⁻¹) (ht' : φ t = t⁻¹) (i : ColShape) :
    φ (cauchyNorm q t P i) = (q/t)^i.size * cauchyNorm q t P i := by
  rw [cauchyNorm, map_kernelNorm φ P P hp, map_kernelBase, hq', ht',
    kernelBase_inversion hq ht hu, kernelNorm_smul]

end
end BCMacdonald.Ward

/-! Single generic basis for the Ward recursion and Cauchy expansion.
All rank and boundary data are parameters. Uniqueness uses the rows
alone and does not assume the denominator bound. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t s : F} {K : Subfield F}

theorem typeA_shape_inversion (h : AlgebraicIndependent ℚ ![q,t])
    {P : Module.Basis ColShape F (MvPolynomial ℕ F)}
    (hp : ∀ i, P i - columnBasis F i.mult ∈ colLower F i.mult)
    (he : ∀ i, vertexMode q⁻¹ t 0 (P i) = colEigen q⁻¹ t i.mult • P i)
    (φ : F →+* F) (hq : φ q = q⁻¹) (ht : φ t = t⁻¹) :
    (∀ i, MvPolynomial.map φ (P i) = P i) ∧
    ∀ i, φ (cauchyNorm q t P i) = (q/t)^i.size * cauchyNorm q t P i := by
  let B := P.reindex ColShape.index.symm
  have hb (d) : B d = P (ColShape.mk d) := P.reindex_apply _ _
  have hp' (d) : B d - columnBasis F d ∈ colLower F d := by
    rw [hb]
    exact hp ⟨d⟩
  have he' (d) : vertexMode q⁻¹ t 0 (B d) = colEigen q⁻¹ t d • B d := by
    rw [hb]
    exact he ⟨d⟩
  have hφ (i : ColShape) : MvPolynomial.map φ (P i) = P i := by
    have hh := typeA_inversion (P := B) h hp' he' φ hq ht i.mult
    rw [hb] at hh
    exact hh
  exact ⟨hφ,cauchyNorm_inversion (q := q) (t := t) (h.ne_zero 0) (h.ne_zero 1)
    (trans_units (h.transcendental 0)) P φ hφ hq ht⟩

def rowSolution (q t T a b c d : F) (L : MvPolynomial ℕ F →ₗ[F] F) : Prop :=
  L 1 = 1 ∧ ∀ k : ℕ, 0 < k → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) k f) = 0

theorem typeA_ward_cauchy [DecidableEq F] (hsq : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (T a b c d : F) (hqK : q ∈ K) (htK : t ∈ K)
    (hΩ : boundaryOmega t T a b c d ∉ K) :
    ∃ (P : Module.Basis ColShape F (MvPolynomial ℕ F)) (L : MvPolynomial ℕ F →ₗ[F] F),
      P 0 = 1 ∧ (∀ i, P i - columnBasis F i.mult ∈ colLower F i.mult) ∧
      VertexData P ColShape.size ColShape.row ColShape.size q⁻¹ t ∧
      VertexData P ColShape.size ColShape.row ColShape.size q t⁻¹ ∧
      CauchyDual q t P ∧
      (∀ φ : F →+* F, φ q = q⁻¹ → φ t = t⁻¹ →
        (∀ i, MvPolynomial.map φ (P i) = P i) ∧
        ∀ i, φ (cauchyNorm q t P i) = (q/t)^i.size * cauchyNorm q t P i) ∧
      rowSolution q t T a b c d L ∧ (∀ M, rowSolution q t T a b c d M → M = L) ∧
      ∀ (i : ColShape) (x : ℕ → K), ∃ w : MvPolynomial (Fin 5) K, aeval ![T,a,b,c,d] w =
        boxDen q t (boundaryOmega t T a b c d) (diagramCells i.row i.size) *
          L (translateP (K.subtype ∘ x) (P i)) := by
  have hs : Transcendental ℚ s := by
    intro hs'
    apply (show Transcendental ℚ q from h.transcendental 0)
    rw [← hsq]
    exact (hs'.isIntegral.pow 2).isAlgebraic
  have hq1 : q ≠ 1 := trans_ne_one (h.transcendental 0)
  have ht1 : t ≠ 1 := trans_ne_one (h.transcendental 1)
  obtain ⟨P,B,h0,hp,hB,H,G⟩ := typeA_records h hqK htK
  obtain ⟨L,⟨hL,hD⟩,_⟩ := existsUnique_rows_boxDen hs hsq h hq1 ht1 H G h0
    ColShape.finite_size ColShape.row_antitone ColShape.origin ColShape.cells_mono ColShape.card
    T a b c d hqK htK hΩ B hB
  have hu := existsUnique_generic_rows hs hsq h hq1 ht1 H G h0 ColShape.finite_size
    (fun i hi => ⟨_,ColShape.origin i hi⟩) T a b c d hqK htK hΩ
  have he (i) : vertexMode q⁻¹ t 0 (P i) = colEigen q⁻¹ t i.mult • P i :=
    H.diagonal (h.ne_zero 1) ht1 i
  exact ⟨P,L,h0,hp,H,G,typeA_cauchy h hp he,typeA_shape_inversion h hp he,hL,
    fun _ hM => hu.unique hM hL,hD⟩

end
end BCMacdonald.Ward
