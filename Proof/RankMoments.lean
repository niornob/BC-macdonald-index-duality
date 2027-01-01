import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Proof.Symmetries

/-! Taking the rank to be an indeterminate suffices to discharge
the nonresonance hypothesis for any nonzero ground parameters. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t a b c d : F}

theorem rankPower_outside {n : ℕ} (hn : 0 < n) :
    (RatFunc.X : RatFunc F)^n ∉ (RatFunc.C : F →+* RatFunc F).fieldRange := by
  intro hh
  obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp hh
  have ht : Transcendental F ((RatFunc.X : RatFunc F)^n) := RatFunc.transcendental_X.pow hn
  rw [← hz] at ht
  exact ht (isAlgebraic_algebraMap z)

theorem rankOmega_outside (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    boundaryOmega (RatFunc.C t) RatFunc.X (RatFunc.C a) (RatFunc.C b)
      (RatFunc.C c) (RatFunc.C d) ∉ (RatFunc.C : F →+* RatFunc F).fieldRange := by
  let z := a*b*c*d/t^2
  have h : z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
    (pow_ne_zero _ ht)
  have he : boundaryOmega (RatFunc.C t) RatFunc.X (RatFunc.C a) (RatFunc.C b)
      (RatFunc.C c) (RatFunc.C d) = RatFunc.X^2 * RatFunc.C z := by
    rw [boundaryOmega]
    simp only [z, map_div₀, map_mul, map_pow, mul_div_assoc]
  rw [he]
  intro hx
  have hh := (RatFunc.C : F →+* RatFunc F).fieldRange.div_mem hx (RatFunc.C.mem_fieldRange_self z)
  rw [mul_div_cancel_right₀ _ ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr h)] at hh
  exact rankPower_outside (by decide : 0 < 2) hh

theorem independent_field_map {E : Type*} [Field E] [CharZero F] [CharZero E]
    (φ : F →+* E) (h : AlgebraicIndependent ℚ ![q,t]) :
    AlgebraicIndependent ℚ ![φ q,φ t] := by
  have he : φ.toRatAlgHom ∘ ![q,t] = ![φ q,φ t] := by funext i; fin_cases i <;> rfl
  rw [← he]
  exact (φ.toRatAlgHom.algebraicIndependent_iff φ.injective).mpr h

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E] {q t : F}

def rawMonic (h : AlgebraicIndependent ℚ ![q,t]) :=
  (monic_typeA_basis h (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1))).exists.choose

theorem rawMonic_spec (h : AlgebraicIndependent ℚ ![q,t]) :
    (∀ i, rawMonic h i - columnBasis F i ∈ colLower F i) ∧
    (∀ i, vertexMode q⁻¹ t 0 (rawMonic h i) = colEigen q⁻¹ t i • rawMonic h i) :=
  (monic_typeA_basis h (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1))).exists.choose_spec

def monicP (h : AlgebraicIndependent ℚ ![q,t]) :
    Module.Basis ColShape F (MvPolynomial ℕ F) := (rawMonic h).reindex ColShape.index

theorem monicP_apply (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) :
    monicP h i = rawMonic h i.mult := (rawMonic h).reindex_apply _ _

theorem monicP_monic (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) :
    monicP h i - columnBasis F i.mult ∈ colLower F i.mult := by
  rw [monicP_apply]
  exact (rawMonic_spec h).1 i.mult

theorem monicP_eigen (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) :
    vertexMode q⁻¹ t 0 (monicP h i) = colEigen q⁻¹ t i.mult • monicP h i := by
  rw [monicP_apply]
  exact (rawMonic_spec h).2 i.mult

theorem monicP_cauchy (h : AlgebraicIndependent ℚ ![q,t]) : CauchyDual q t (monicP h) :=
  typeA_cauchy h (monicP_monic h) (monicP_eigen h)

theorem monicP_weight (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) :
    HasWeight (monicP h i) i.size := colMonic_weight (monicP_monic h i)

theorem monicP_records [DecidableEq F] (h : AlgebraicIndependent ℚ ![q,t]) :
    monicP h 0 = 1 ∧
    VertexData (monicP h) ColShape.size ColShape.row ColShape.size q⁻¹ t ∧
    VertexData (monicP h) ColShape.size ColShape.row ColShape.size q t⁻¹ :=
  (typeA_relations h).records h (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1)) (rawMonic_spec h).1 (rawMonic_spec h).2

theorem monicP_unique (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape)
    {p : MvPolynomial ℕ F} (hp : p - columnBasis F i.mult ∈ colLower F i.mult)
    (he : vertexMode q⁻¹ t 0 p = colEigen q⁻¹ t i.mult • p) : p = monicP h i := by
  rw [monicP_apply]
  exact monic_eigen_unique (A := vertexLinear q⁻¹ t 0) (P := rawMonic h)
    (rawMonic_spec h).2 (colEigen_injective h (trans_ne_one (h.transcendental 0))
      (trans_ne_one (h.transcendental 1))) (rawMonic_spec h).1 i.mult hp he

theorem map_monicP (φ : F →+* E) (h : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) :
    MvPolynomial.map φ (monicP h i) = monicP (independent_field_map φ h) i := by
  apply monicP_unique
  · have hh := map_colLower φ (monicP_monic h i)
    rw [map_sub, map_columnBasis] at hh
    exact hh
  · have hh := congrArg (MvPolynomial.map φ) (monicP_eigen h i)
    rw [map_vertexMode, smul_eq_C_mul, map_mul, MvPolynomial.map_C, colEigen, map_vertexEigen,
      map_inv₀, ← smul_eq_C_mul] at hh
    exact hh

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward MvPolynomial
noncomputable section

abbrev fieldIndependent {F : Type*} [Field F] [CharZero F] (a b : F) :=
  AlgebraicIndependent ℚ ![a,b]

theorem independent_change {F : Type*} [CommRing F] (A B : Algebra ℚ F)
    (a b : F) (h : @AlgebraicIndependent (Fin 2) ℚ F ![a,b] _ _ A) :
    @AlgebraicIndependent (Fin 2) ℚ F ![a,b] _ _ B := by
  have he : A = B := Subsingleton.elim _ _
  subst B
  exact h

set_option maxHeartbeats 850000 in
theorem ground_independent : fieldIndependent q t :=
  @independent_change K OreLocalization.instCommRing OreLocalization.instAlgebra
    DivisionRing.toRatAlgebra q t generic_independent

def groundP := monicP (q := q) (t := t) ground_independent

theorem groundP_cauchy : CauchyDual q t groundP := monicP_cauchy (q := q) (t := t) ground_independent

def boundaryB : Fin 4 → K := ![t,-1,sqrtQ,-sqrtQ]
def boundaryC : Fin 4 → K := ![sqrtT,-sqrtT,sqrtQ*sqrtT,-(sqrtQ*sqrtT)]

theorem boundaryB_ne : ∀ i, boundaryB i ≠ 0 := by
  intro i
  fin_cases i <;> simp [boundaryB, parameters.t_ne, sqrt_parameters.q_ne]

theorem boundaryC_ne : ∀ i, boundaryC i ≠ 0 := by
  intro i
  fin_cases i <;> simp [boundaryC, sqrt_parameters.t_ne, sqrt_parameters.q_ne]

theorem boundaryB_star : ∀ i, groundStar (boundaryB i) = (boundaryB i)⁻¹ := by
  intro i
  fin_cases i <;> simp [boundaryB, groundStar_t, groundStar_sqrtQ]

theorem boundaryC_star : ∀ i, groundStar (boundaryC i) = (boundaryC i)⁻¹ := by
  intro i
  fin_cases i <;> simp [boundaryC, groundStar_sqrtT, groundStar_sqrtQ, mul_comm]

theorem boundaryB_prod : ∏ i, boundaryB i = t*q := by
  rw [Fin.prod_univ_four]
  simp [boundaryB, q]
  ring

theorem boundaryC_prod : ∏ i, boundaryC i = t^2*q := by
  rw [Fin.prod_univ_four]
  simp [boundaryC, q, t]
  ring

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {q : F}

theorem powerNumer_reverse
    (φ : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ)
    (hc : ∀ a, φ (lc a) = lc a) (hp : ∀ k, φ (lp k) = lp (-k))
    (hq : q ≠ 0) {r : ℕ} (hr : 0 < r) :
    φ (powerNumerL q⁻¹ r) = lc ((q⁻¹)^(r-1)) * lp (-2) * powerNumerL q r := by
  rw [powerNumerL, map_mul, hp, map_sum, ← sum_range_reflect, powerNumerL,
    mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [map_mul, map_pow, map_pow, map_mul, hp, hp, hc, neg_neg, mul_pow, mul_pow,
    show r-1-(r-1-j) = j by omega]
  have hsc : lc ((q⁻¹)^(r-1)) * lc q^(r-1-j) = lc (q⁻¹)^j := by
    rw [← map_pow, ← map_mul, ← map_pow, inv_pow, inv_pow]
    congr 1
    have he : q^(r-1) = q^j * q^(r-1-j) := by rw [← pow_add]; congr 1; omega
    rw [he]
    field_simp
  have hz : (lp (-2) : AddMonoidAlgebra F ℤ) * lp 1 = lp (-1) := by
    rw [lp_mul]; rfl
  calc
    _ = (lc ((q⁻¹)^(r-1)) * lc q^(r-1-j)) * (lp (-2)*lp 1) *
        (lp 1)^j * (lp (-1))^(r-1-j) := by rw [hsc, hz]; ring
    _ = _ := by ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {a b c d : F}

theorem fourNumer_reverse
    (φ : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ)
    (hc : ∀ a, φ (lc a) = lc a) (hp : ∀ k, φ (lp k) = lp (-k))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc' : c ≠ 0) (hd : d ≠ 0) :
    φ (fourNumerL a⁻¹ b⁻¹ c⁻¹ d⁻¹) =
      lc ((a*b*c*d)⁻¹) * lp 4 * fourNumerL a b c d := by
  have hfac (x : F) (hx : x ≠ 0) :
      1 - lc x⁻¹ * lp 1 = -(lc x⁻¹ * lp 1) * (1 - lc x * lp (-1)) := by
    have hmul : lc x⁻¹ * lc x = (1 : AddMonoidAlgebra F ℤ) := by
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
    have hpow : lp 1 * lp (-1) = (1 : AddMonoidAlgebra F ℤ) := by
      rw [lp_mul]
      norm_num [lp_zero]
    have hcross : (lc x⁻¹ * lp 1) * (lc x * lp (-1)) = 1 := by
      calc
        _ = (lc x⁻¹ * lc x) * (lp 1 * lp (-1)) := by ring
        _ = 1 := by rw [hmul, hpow]; simp
    calc
      1 - lc x⁻¹ * lp 1 = (lc x⁻¹ * lp 1) * (lc x * lp (-1)) - lc x⁻¹ * lp 1 := by
        rw [hcross]
      _ = -(lc x⁻¹ * lp 1) * (1 - lc x * lp (-1)) := by ring
  rw [fourNumerL]
  simp only [map_mul, map_sub, map_one, hc, hp]
  simp only [neg_neg]
  rw [hfac a ha, hfac b hb, hfac c hc', hfac d hd]
  have hprod : lc a⁻¹ * lc b⁻¹ * lc c⁻¹ * lc d⁻¹ = lc ((a*b*c*d)⁻¹) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    simp only [mul_inv]
  have hfour : lp 1 * lp 1 * lp 1 * lp 1 = (lp 4 : AddMonoidAlgebra F ℤ) := by
    rw [lp_mul, lp_mul, lp_mul]
    rfl
  rw [← hprod, ← hfour, fourNumerL]
  ring

theorem liftDeleted_reverse
    (φ : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ)
    (hc : ∀ a, φ (lc a) = lc a) (hp : ∀ k, φ (lp k) = lp (-k))
    (x : ℕ → F) (p : MvPolynomial ℕ F) : φ (liftDeleted x p) = liftDeleted x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [liftDeleted, hc]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, ih]
    congr 1
    simp [liftDeleted, hc, hp]
    ring

end
end BCMacdonald.Ward

/-! Row-level inversion. Reflection of the cancelled power test
contributes q^(1-r) and a translation by two in the Laurent exponent. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t T a b c d : F}

theorem testNumer_reverse (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (x : ℕ → F) {r : ℕ} (hr : 0 < r) (f : MvPolynomial ℕ F) :
    lp (-2) * laurReverse (testNumerL x (fourNumerL a⁻¹ b⁻¹ c⁻¹ d⁻¹) q⁻¹ r f) =
      lc ((a*b*c*d)⁻¹ * (q⁻¹)^(r-1)) * testNumerL x (fourNumerL a b c d) q r f := by
  rw [testNumerL, map_mul, map_mul,
    fourNumer_reverse laurReverse laurReverse_lc laurReverse_lp ha hb hc hd,
    powerNumer_reverse laurReverse laurReverse_lc laurReverse_lp hq hr,
    liftDeleted_reverse laurReverse laurReverse_lc laurReverse_lp, testNumerL, map_mul lc]
  have hz : (lp (-2) : AddMonoidAlgebra F ℤ) * lp 4 * lp (-2) = 1 := by
    rw [lp_mul, lp_mul]
    exact lp_zero
  conv_rhs => lhs; rw [← one_mul (lc _ * lc _), ← hz]
  ring

variable [CharZero F]

theorem polynomialRow_invert (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hT : T ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {r : ℕ} (hr : 0 < r) (f : MvPolynomial ℕ F) :
    polynomialRow q⁻¹ t⁻¹ T⁻¹ (fourNumerL a⁻¹ b⁻¹ c⁻¹ d⁻¹) r f =
      (t/T^2 * ((a*b*c*d)⁻¹ * (q⁻¹)^(r-1))) • polynomialRow q t T (fourNumerL a b c d) r f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_polynomialRow, smul_eq_C_mul, map_mul, eval_C, eval_polynomialRow,
    wardRow, wardRow, modeMap_reverse ht ht1 hT, testNumer_reverse hq ha hb hc hd _ hr,
    modeMap_lc_mul]
  simp only [mul_assoc]

theorem rowSolution.invert (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hT : T ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {L : MvPolynomial ℕ F →ₗ[F] F} (h : rowSolution q t T a b c d L) :
    rowSolution q⁻¹ t⁻¹ T⁻¹ a⁻¹ b⁻¹ c⁻¹ d⁻¹ L := by
  refine ⟨h.1,fun r hr f => ?_⟩
  rw [polynomialRow_invert hq ht ht1 hT ha hb hc hd hr, map_smul, h.2 r hr, smul_zero]

end
end BCMacdonald.Ward

/-! Specializing symmetries of the normalized rows to parameter
automorphisms of a common field. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] {q t T a b c d : F}

def pullRow (φ : F ≃+* E) (M : MvPolynomial ℕ E →ₗ[E] E) :
    MvPolynomial ℕ F →ₗ[F] F where
  toFun p := φ.symm (M (MvPolynomial.map φ.toRingHom p))
  map_add' f g := by rw [map_add, map_add, map_add]
  map_smul' z f := by
    rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← smul_eq_C_mul, map_smul,
      smul_eq_mul, map_mul, smul_eq_mul, RingHom.id_apply]
    simp

variable [CharZero F] [CharZero E]

theorem rowSolution.pull (ht : t ≠ 0) (ht1 : t ≠ 1)
    (φ : F ≃+* E) {M : MvPolynomial ℕ E →ₗ[E] E}
    (h : rowSolution (φ q) (φ t) (φ T) (φ a) (φ b) (φ c) (φ d) M) :
    rowSolution q t T a b c d (pullRow φ M) := by
  constructor
  · change φ.symm (M (MvPolynomial.map φ.toRingHom 1)) = 1
    rw [map_one, h.1, map_one]
  · intro r hr f
    change φ.symm (M (MvPolynomial.map φ.toRingHom _)) = 0
    have he : changeL φ.toRingHom (fourNumerL a b c d) = fourNumerL (φ a) (φ b) (φ c) (φ d) := by
      simp only [fourNumerL, map_mul, map_sub, map_one, changeL_lc, changeL_lp]
      rfl
    rw [map_polynomialRow φ.toRingHom ht ht1, he]
    exact (congrArg φ.symm (h.2 r hr _)).trans (map_zero φ.symm)

theorem row_scalar_equiv (ht : t ≠ 0) (ht1 : t ≠ 1) (φ : F ≃+* E)
    {L : MvPolynomial ℕ F →ₗ[F] F} {M : MvPolynomial ℕ E →ₗ[E] E}
    (hL : ∀ N, rowSolution q t T a b c d N → N = L)
    (hM : rowSolution (φ q) (φ t) (φ T) (φ a) (φ b) (φ c) (φ d) M)
    (f : MvPolynomial ℕ F) :
    φ (L f) = M (MvPolynomial.map φ.toRingHom f) := by
  rw [← hL _ (hM.pull ht ht1 φ)]
  exact φ.apply_symm_apply _

theorem row_inversion (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hT : T ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {L : MvPolynomial ℕ F →ₗ[F] F} (h : rowSolution q t T a b c d L)
    (hu : ∀ N, rowSolution q t T a b c d N → N = L)
    (φ : F ≃+* F) (iq : φ q = q⁻¹) (it : φ t = t⁻¹) (iT : φ T = T⁻¹)
    (ia : φ a = a⁻¹) (ib : φ b = b⁻¹) (ic : φ c = c⁻¹) (id' : φ d = d⁻¹)
    (f : MvPolynomial ℕ F) :
    φ (L f) = L (MvPolynomial.map φ.toRingHom f) := by
  apply row_scalar_equiv ht ht1 φ hu
  rw [iq,it,iT,ia,ib,ic,id']
  exact h.invert hq ht ht1 hT ha hb hc hd

end
end BCMacdonald.Ward

/-! The normalized solution is uniquely determined by the row
parameters alone. Choices of square root and field of definition
only enter its existence and the certificate for its denominator. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t T s : F} {b : Fin 4 → F} {K : Subfield F}

def HasRows (q t T : F) (b : Fin 4 → F) : Prop := ∃! M, tupleSolution q t T b M

def rowsAt (h : HasRows q t T b) : MvPolynomial ℕ F →ₗ[F] F := h.exists.choose

theorem rowsAt_spec (h : HasRows q t T b) : tupleSolution q t T b (rowsAt h) :=
  h.exists.choose_spec

theorem rowsAt_unique (h : HasRows q t T b) (N) (hn : tupleSolution q t T b N) :
    N = rowsAt h := h.unique hn (rowsAt_spec h)

variable [CharZero F]

theorem rows_exist (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t T b ∉ K) : HasRows q t T b := by
  classical
  obtain ⟨_,L,_,_,_,_,_,_,hl,hu,_⟩ :=
    typeA_ward_cauchy hs h T (b 0) (b 1) (b 2) (b 3) hqK htK ho
  exact ⟨L,hl,hu⟩

theorem rowsAt_boxDen (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t T b ∉ K)
    (H : HasRows q t T b) (i : ColShape) (x : ℕ → K) :
    ∃ w : MvPolynomial (Fin 5) K, aeval ![T,b 0,b 1,b 2,b 3] w =
      boxDen q t (tupleOmega t T b) (diagramCells i.row i.size) *
        rowsAt H (translateP (K.subtype ∘ x) (monicP h i)) := by
  classical
  obtain ⟨P,L,_,hp,A,_,_,_,hl,_,hd⟩ :=
    typeA_ward_cauchy hs h T (b 0) (b 1) (b 2) (b 3) hqK htK ho
  have he : P i = monicP h i :=
    monicP_unique h i (hp i) (A.diagonal (h.ne_zero 1) (trans_ne_one (h.transcendental 1)) i)
  have heq := hd i x
  rw [he,rowsAt_unique H L hl] at heq
  exact heq

theorem rowsAt_flip (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t T b ∉ K) (hb : ∀ i, b i ≠ 0)
    {S : Finset (Fin 4)} (he : Even S.card) (H : HasRows q t T b) :
    ∃ H' : HasRows q t (flipRank t T b S) (flipLetters t b S),
      ∀ f, rowsAt H f = rowsAt H' (translateP (flipShift t b S) f) := by
  have ht : t ≠ 0 := h.ne_zero 1
  have ho' : tupleOmega t (flipRank t T b S) (flipLetters t b S) ∉ K := by
    rwa [flipOmega ht hb T he]
  have H' := rows_exist hs h hqK htK ho'
  exact ⟨H',even_flip ht (trans_units (h.transcendental 1)) hb he
    (rowsAt_unique H) (rowsAt_spec H')⟩

end
end BCMacdonald.Ward

/-! Rank automorphisms on the rational line. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

def reciprocalEval (e : F ≃+* F) : F[X] →+* RatFunc F :=
  eval₂RingHom (RatFunc.C.comp e.toRingHom) RatFunc.X⁻¹

theorem reciprocalEval_C (e : F ≃+* F) (a : F) :
    reciprocalEval e (C a) = RatFunc.C (e a) := by simp [reciprocalEval]

theorem reciprocalEval_X (e : F ≃+* F) :
    reciprocalEval e X = RatFunc.X⁻¹ := by simp [reciprocalEval]

theorem reciprocalEval_reversible (e : F ≃+* F) (he : Function.Involutive e) (p : F[X]) :
    reversibleAt (algebraMap F[X] (RatFunc F)) (reciprocalEval e)
      (algebraMap F[X] (RatFunc F) p) (reciprocalEval e p) := by
  apply reversibleAt.poly
  · intro a
    have hh := reversibleAt.basic (algebraMap F[X] (RatFunc F)) (reciprocalEval e) (C (e a))
    rw [reciprocalEval_C, he a, RatFunc.algebraMap_C] at hh
    rw [reciprocalEval_C, RatFunc.algebraMap_C]
    exact hh
  · exact reversibleAt.reciprocal (d := X) (RatFunc.algebraMap_ne_zero X_ne_zero)
      (reciprocalEval_X e)

def rankStar (e : F ≃+* F) (he : Function.Involutive e) : RatFunc F ≃+* RatFunc F :=
  reversibleEquiv _ (reciprocalEval_reversible e he)

theorem rankStar_C (e : F ≃+* F) (he : Function.Involutive e) (a : F) :
    rankStar e he (RatFunc.C a) = RatFunc.C (e a) :=
  (reversibleEquiv_apply _ (reciprocalEval_reversible e he) (C a)).trans (reciprocalEval_C e a)

theorem rankStar_X (e : F ≃+* F) (he : Function.Involutive e) :
    rankStar e he RatFunc.X = RatFunc.X⁻¹ :=
  (reversibleEquiv_apply _ (reciprocalEval_reversible e he) X).trans (reciprocalEval_X e)

def negativeEval : F[X] →+* RatFunc F := eval₂RingHom RatFunc.C (-RatFunc.X)

theorem negativeEval_reversible (p : F[X]) :
    reversibleAt (algebraMap F[X] (RatFunc F)) negativeEval
      (algebraMap F[X] (RatFunc F) p) (negativeEval p) := by
  apply reversibleAt.poly
  · intro a
    have hh := reversibleAt.basic (algebraMap F[X] (RatFunc F)) negativeEval (C a)
    simpa [negativeEval] using hh
  · have hh := reversibleAt.basic (algebraMap F[X] (RatFunc F)) negativeEval (-X)
    simpa [negativeEval] using hh

def rankNeg (F : Type*) [Field F] : RatFunc F ≃+* RatFunc F :=
  reversibleEquiv _ negativeEval_reversible

theorem rankNeg_C (a : F) : rankNeg F (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C, rankNeg, reversibleEquiv_apply]
  simp [negativeEval]

theorem rankNeg_X : rankNeg F RatFunc.X = -RatFunc.X := by
  rw [← RatFunc.algebraMap_X, rankNeg, reversibleEquiv_apply]
  simp [negativeEval]

end
end BCMacdonald.Ward

/-! Working over F(T), turn the simultaneous five-parameter witness
into an ordinary polynomial certificate in the rank. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t s : F} {b : Fin 4 → F}

abbrev rankGround (F : Type*) [Field F] := (RatFunc.C : F →+* RatFunc F).fieldRange

def rankLetters (b : Fin 4 → F) := RatFunc.C ∘ b

theorem rankOmega_ne (ht : t ≠ 0) (hb : ∀ i, b i ≠ 0) :
    tupleOmega (RatFunc.C t) RatFunc.X (rankLetters b) ∉ rankGround F :=
  rankOmega_outside ht (hb 0) (hb 1) (hb 2) (hb 3)

theorem rank_eval_poly (z : Fin 5 → RatFunc F)
    (hz : ∀ i, z i ∈ (algebraMap (Polynomial F) (RatFunc F)).range)
    (w : MvPolynomial (Fin 5) (rankGround F)) :
    aeval z w ∈ (algebraMap (Polynomial F) (RatFunc F)).range := by
  let D := (algebraMap (Polynomial F) (RatFunc F)).range
  induction w using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp a.property
    rw [aeval_C]
    exact ⟨Polynomial.C c, (RatFunc.algebraMap_C c).trans hc⟩
  | add p r hp hr => rw [map_add]; exact D.add_mem hp hr
  | mul_X p i hp => rw [map_mul, aeval_X]; exact D.mul_mem hp (hz i)

theorem rank_five_poly (b : Fin 4 → F) (w : MvPolynomial (Fin 5) (rankGround F)) :
    ∃ p : Polynomial F, algebraMap (Polynomial F) (RatFunc F) p =
      aeval ![RatFunc.X, RatFunc.C (b 0), RatFunc.C (b 1), RatFunc.C (b 2), RatFunc.C (b 3)] w := by
  apply rank_eval_poly _ _ w
  intro i
  fin_cases i
  · exact ⟨Polynomial.X, RatFunc.algebraMap_X⟩
  · exact ⟨Polynomial.C (b 0), RatFunc.algebraMap_C _⟩
  · exact ⟨Polynomial.C (b 1), RatFunc.algebraMap_C _⟩
  · exact ⟨Polynomial.C (b 2), RatFunc.algebraMap_C _⟩
  · exact ⟨Polynomial.C (b 3), RatFunc.algebraMap_C _⟩

variable [CharZero F]

theorem rank_hasRows (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, b i ≠ 0) :
    HasRows (RatFunc.C q) (RatFunc.C t) RatFunc.X (rankLetters b) :=
  rows_exist (s := RatFunc.C s) (by rw [← map_pow, hs])
    (independent_field_map RatFunc.C h) (RatFunc.C.mem_fieldRange_self q)
    (RatFunc.C.mem_fieldRange_self t) (rankOmega_ne (h.ne_zero 1) hb)

set_option maxHeartbeats 800000 in
theorem rank_box_certificate (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, b i ≠ 0) (i : ColShape) (x : ℕ → F) :
    ∃ p : Polynomial F, algebraMap (Polynomial F) (RatFunc F) p =
      boxDen (RatFunc.C q) (RatFunc.C t) (tupleOmega (RatFunc.C t) RatFunc.X (rankLetters b))
        (diagramCells i.row i.size) *
      rowsAt (rank_hasRows hs h hb)
        (MvPolynomial.map RatFunc.C (translateP x (monicP h i))) := by
  let y : ℕ → rankGround F := fun j => ⟨RatFunc.C (x j), ⟨x j,rfl⟩⟩
  obtain ⟨w,hw⟩ := rowsAt_boxDen (b := rankLetters b) (K := rankGround F)
    (q := RatFunc.C q) (t := RatFunc.C t) (T := RatFunc.X) (s := RatFunc.C s) (by rw [← map_pow, hs])
    (independent_field_map RatFunc.C h) ⟨q,rfl⟩
    ⟨t,rfl⟩ (rankOmega_ne (h.ne_zero 1) hb) (rank_hasRows hs h hb) i y
  obtain ⟨p,hp⟩ := rank_five_poly b w
  rw [map_translateP, map_monicP]
  have hy : (rankGround F).subtype ∘ y = RatFunc.C ∘ x := rfl
  rw [hy] at hw
  exact ⟨p,hp.trans hw⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t s : F} {b : Fin 4 → F}

def rankMoment (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, b i ≠ 0) (x : ℕ → F) (i : ColShape) : RatFunc F :=
  rowsAt (rank_hasRows hs h hb)
    (MvPolynomial.map RatFunc.C (translateP x (monicP h i)))

omit [CharZero F] in
theorem rankStar_map (e : F ≃+* F) (he : Function.Involutive e)
    (p : MvPolynomial ℕ F) :
    MvPolynomial.map (rankStar e he).toRingHom (MvPolynomial.map RatFunc.C p) =
      MvPolynomial.map RatFunc.C (MvPolynomial.map e.toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, map_C, map_C, map_C]
    exact congrArg C (rankStar_C e he a)
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, map_X, hp]

omit [CharZero F] in
theorem rankNeg_map (p : MvPolynomial ℕ F) :
    MvPolynomial.map (rankNeg F).toRingHom (MvPolynomial.map RatFunc.C p) =
      MvPolynomial.map RatFunc.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, map_C]
    exact congrArg C (rankNeg_C a)
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, map_X, hp]

theorem rankMoment_star (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, b i ≠ 0) (e : F ≃+* F) (he : Function.Involutive e)
    (hq : e q = q⁻¹) (ht : e t = t⁻¹) (hi : ∀ j, e (b j) = (b j)⁻¹)
    (x : ℕ → F) (hx : ∀ j, e (x j) = x j) (i : ColShape) :
    rankStar e he (rankMoment hs h hb x i) = rankMoment hs h hb x i := by
  have H := rank_hasRows hs h hb
  have hg := independent_field_map RatFunc.C h
  have hz : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hC (j) : rankLetters b j ≠ 0 := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr (hb j)
  have he' (a : F) (ha : e a = a⁻¹) :
      rankStar e he (RatFunc.C a) = (RatFunc.C a)⁻¹ := by rw [rankStar_C, ha, map_inv₀]
  have hB (j) : rankStar e he (rankLetters b j) = (rankLetters b j)⁻¹ := he' _ (hi j)
  have hP := (typeA_shape_inversion h (monicP_monic h) (monicP_eigen h) e.toRingHom hq ht).1 i
  have heq : e.toRingHom ∘ x = x := funext hx
  have hu := row_inversion (q := RatFunc.C q) (t := RatFunc.C t) (hg.ne_zero 0) (hg.ne_zero 1)
    (trans_ne_one (hg.transcendental 1)) hz (hC 0) (hC 1) (hC 2) (hC 3)
    (rowsAt_spec H) (rowsAt_unique H) (rankStar e he) (he' q hq) (he' t ht)
    (rankStar_X e he) (hB 0) (hB 1) (hB 2) (hB 3)
  unfold rankMoment
  rw [hu, rankStar_map, map_translateP, heq, hP]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t s u v : F}

theorem rankNeg_rows (h : AlgebraicIndependent ℚ ![q,t]) {a b c d : F}
    {L : MvPolynomial ℕ (RatFunc F) →ₗ[RatFunc F] RatFunc F}
    (hL : rowSolution (RatFunc.C q) (RatFunc.C t) RatFunc.X
      (RatFunc.C a) (RatFunc.C b) (RatFunc.C c) (RatFunc.C d) L) :
    rowSolution (RatFunc.C q) (RatFunc.C t) (-RatFunc.X)
      (RatFunc.C a) (RatFunc.C b) (RatFunc.C c) (RatFunc.C d) (pullRow (rankNeg F) L) := by
  have hg := independent_field_map RatFunc.C h
  apply rowSolution.pull (show RatFunc.C t ≠ 0 from hg.ne_zero 1)
    (trans_ne_one (hg.transcendental 1))
  rw [rankNeg_C, rankNeg_C, map_neg, rankNeg_X, neg_neg, rankNeg_C, rankNeg_C, rankNeg_C, rankNeg_C]
  exact hL

omit [CharZero F] in
theorem rankNeg_pull (L : MvPolynomial ℕ (RatFunc F) →ₗ[RatFunc F] RatFunc F)
    (p : MvPolynomial ℕ F) :
    pullRow (rankNeg F) L (MvPolynomial.map RatFunc.C p) =
      rankNeg F (L (MvPolynomial.map RatFunc.C p)) := by
  change rankNeg F (L (MvPolynomial.map (rankNeg F).toRingHom _)) = _
  rw [rankNeg_map]

theorem rank_B_parity (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, (![t,-1,s,-s] : Fin 4 → F) i ≠ 0) (i : ColShape) :
    rankMoment hs h hb 1 i = (-1:RatFunc F)^i.size * rankNeg F (rankMoment hs h hb 1 i) := by
  let H := rank_hasRows hs h hb
  have hg := independent_field_map RatFunc.C h
  have ht : RatFunc.C t ≠ 0 := hg.ne_zero 1
  have hu : Kernel.UnitsAt (RatFunc.C t) := trans_units (hg.transcendental 1)
  have hn := rankNeg_rows h (a := t) (b := -1) (c := s) (d := -s)
    (L := rowsAt H) (rowsAt_spec H)
  rw [map_neg, map_one, map_neg] at hn
  have hl : ∀ N, rowSolution (RatFunc.C q) (RatFunc.C t) RatFunc.X (RatFunc.C t)
      (-1) (RatFunc.C s) (-RatFunc.C s) N → N = rowsAt H := by
    intro N hN
    apply rowsAt_unique H
    change rowSolution _ _ _ (RatFunc.C t) (RatFunc.C (-1)) (RatFunc.C s) (RatFunc.C (-s)) _
    rw [map_neg, map_one, map_neg]
    exact hN
  have he := completed_B_parity ht hu hl hn (monicP_weight hg i)
  have hmap : MvPolynomial.map RatFunc.C (translateP 1 (monicP h i)) =
      translateP 1 (monicP hg i) := by
    rw [map_translateP, map_monicP, show (RatFunc.C : F →+* RatFunc F) ∘ (1 : ℕ → F) = 1 by
      funext j; simp]
  rw [← hmap, rankNeg_pull] at he
  exact he

theorem rank_C_parity (hs : s^2 = q) (h : AlgebraicIndependent ℚ ![q,t])
    (hu : u^2 = t) (hb : ∀ i, (![u,-u,v,-v] : Fin 4 → F) i ≠ 0) (i : ColShape) :
    rankMoment hs h hb 0 i = rankNeg F (rankMoment hs h hb 0 i) ∧
    (Odd i.size → rankMoment hs h hb 0 i = 0) := by
  let H := rank_hasRows hs h hb
  have hg := independent_field_map RatFunc.C h
  have ht : RatFunc.C t ≠ 0 := hg.ne_zero 1
  have hu' : Kernel.UnitsAt (RatFunc.C t) := trans_units (hg.transcendental 1)
  have hr : (RatFunc.C u)^2 = RatFunc.C t := by rw [← map_pow, hu]
  have hn := rankNeg_rows h (a := u) (b := -u) (c := v) (d := -v)
    (L := rowsAt H) (rowsAt_spec H)
  rw [map_neg, map_neg] at hn
  have hl (N) : rowSolution (RatFunc.C q) (RatFunc.C t) RatFunc.X (RatFunc.C u)
      (-RatFunc.C u) (RatFunc.C v) (-RatFunc.C v) N ↔ tupleSolution (RatFunc.C q) (RatFunc.C t) RatFunc.X (rankLetters ![u,-u,v,-v]) N := by
    simp [tupleSolution,rankLetters]
  have heq := fun N hN => rowsAt_unique H N ((hl N).mp hN)
  have he := completed_C_parity ht hu' hr heq hn (MvPolynomial.map RatFunc.C (monicP h i))
  rw [rankNeg_pull] at he
  unfold rankMoment
  rw [translateP_zero]
  refine ⟨he,?_⟩
  rw [map_monicP]
  exact completed_C_odd ht (trans_ne_one (hg.transcendental 1))
    ((hl _).mpr (rowsAt_spec H)) heq (monicP_weight hg i)

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward
noncomputable section

def momentB (i : ColShape) : RatFunc K :=
  rankMoment (s := sqrtQ) (q := q) (t := t) (b := boundaryB)
    rfl ground_independent boundaryB_ne 1 i

def momentC (i : ColShape) : RatFunc K :=
  rankMoment (s := sqrtQ) (q := q) (t := t) (b := boundaryC)
    rfl ground_independent boundaryC_ne 0 i

def momentStar : RatFunc K ≃+* RatFunc K := rankStar groundStar groundStar_twice

theorem momentB_star (i : ColShape) : momentStar (momentB i) = momentB i :=
  rankMoment_star (s := sqrtQ) (q := q) (t := t) (b := boundaryB)
    rfl ground_independent boundaryB_ne groundStar groundStar_twice
    groundStar_q groundStar_t boundaryB_star 1 (by intro j; simp) i

theorem momentC_star (i : ColShape) : momentStar (momentC i) = momentC i :=
  rankMoment_star (s := sqrtQ) (q := q) (t := t) (b := boundaryC)
    rfl ground_independent boundaryC_ne groundStar groundStar_twice
    groundStar_q groundStar_t boundaryC_star 0 (by intro j; simp) i

theorem momentB_parity (i : ColShape) :
    momentB i = (-1 : RatFunc K)^i.size * rankNeg K (momentB i) :=
  rank_B_parity (s := sqrtQ) (q := q) (t := t) rfl ground_independent boundaryB_ne i

theorem momentC_parity (i : ColShape) :
    momentC i = rankNeg K (momentC i) ∧ (Odd i.size → momentC i = 0) :=
  rank_C_parity (s := sqrtQ) (q := q) (t := t) (u := sqrtT) (v := sqrtQ*sqrtT)
    rfl ground_independent rfl boundaryC_ne i

end
end BCMacdonald.Generic

/-! The precise polynomial denominator in the independent rank variable. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

def rankDenPoly (q t z : F) (S : Finset (ℕ × ℕ)) : Polynomial F :=
  ∏ ij ∈ S, (1 - X^2 * C (z * boxWeight q t ij))

theorem rankDenPoly_const (q t z : F) (S : Finset (ℕ × ℕ)) :
    constantCoeff (rankDenPoly q t z S) = 1 := by
  simp [rankDenPoly]

theorem rankDenPoly_degree (q t z : F) (S : Finset (ℕ × ℕ)) :
    (rankDenPoly q t z S).natDegree ≤ 2 * S.card := by
  unfold rankDenPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ij ∈ S, (2 : ℕ) := by
      refine Finset.sum_le_sum (fun ij _ => natDegree_sub_le _ _ |>.trans ?_)
      exact max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow]))
    _ = _ := by simp [Nat.mul_comm]

theorem rankDenPoly_apply (q t z : F) (S : Finset (ℕ × ℕ)) :
    algebraMap (Polynomial F) (RatFunc F) (rankDenPoly q t z S) =
      boxDen (RatFunc.C q) (RatFunc.C t) (RatFunc.X^2 * RatFunc.C z) S := by
  rw [rankDenPoly, map_prod, boxDen]
  refine Finset.prod_congr rfl ?_
  intro ij _
  simp only [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    boxWeight, map_inv₀, mul_assoc]

theorem rank_tupleOmega (t : F) (b : Fin 4 → F) :
    tupleOmega (RatFunc.C t) RatFunc.X (rankLetters b) =
      RatFunc.X^2 * RatFunc.C ((∏ j, b j)/t^2) := by
  rw [tupleOmega_prod, map_div₀, map_pow, map_prod, ← mul_div_assoc]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

theorem rankStar_reflect (e : F ≃+* F) (he : Function.Involutive e)
    (p : Polynomial F) (N : ℕ) (h : p.natDegree ≤ N) :
    algebraMap (Polynomial F) (RatFunc F) ((Polynomial.reflect N p).map e.toRingHom) *
      (RatFunc.X⁻¹)^N = rankStar e he (algebraMap (Polynomial F) (RatFunc F) p) := by
  let f := (RatFunc.C : F →+* RatFunc F).comp e.toRingHom
  have ha (r : Polynomial F) : eval₂ f RatFunc.X r =
      algebraMap (Polynomial F) (RatFunc F) (r.map e.toRingHom) := by
    induction r using Polynomial.induction_on' with
    | add a b ia ib => rw [eval₂_add, ia, ib, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, f]
  have hb (r : Polynomial F) : eval₂ f RatFunc.X⁻¹ r =
      rankStar e he (algebraMap (Polynomial F) (RatFunc F) r) := by
    induction r using Polynomial.induction_on' with
    | add a b ia ib => rw [eval₂_add, ia, ib, map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, f, rankStar_X, rankStar_C]
  have hx : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  letI := invertibleOfNonzero (inv_ne_zero hx)
  have hh := eval₂_reflect_mul_pow f (RatFunc.X⁻¹) N p h
  rw [invOf_eq_inv, inv_inv, ha, hb] at hh
  exact hh

theorem rankStar_degree (e : F ≃+* F) (he : Function.Involutive e)
    (p D : Polynomial F) (hD : constantCoeff D = 1) (M : RatFunc F)
    (hp : algebraMap (Polynomial F) (RatFunc F) p =
      algebraMap (Polynomial F) (RatFunc F) D * M) (hm : rankStar e he M = M) :
    p.natDegree ≤ D.natDegree := by
  by_contra! h
  have hx : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hc := congrArg (rankStar e he) hp
  rw [map_mul, hm, ← rankStar_reflect e he p _ le_rfl,
    ← rankStar_reflect e he D _ h.le, mul_right_comm] at hc
  replace hc := mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hx)) hc
  have eq : (Polynomial.reflect p.natDegree p).map e.toRingHom * D =
      (Polynomial.reflect p.natDegree D).map e.toRingHom * p := by
    apply RatFunc.algebraMap_injective
    rw [map_mul, map_mul, hp, hc, mul_assoc, mul_comm M]
  have hv := congrArg constantCoeff eq
  rw [map_mul, map_mul, hD, mul_one] at hv
  change coeff ((Polynomial.reflect p.natDegree p).map e.toRingHom) 0 =
    coeff ((Polynomial.reflect p.natDegree D).map e.toRingHom) 0 * constantCoeff p at hv
  rw [coeff_map, coeff_map, coeff_reflect, coeff_reflect, revAt_zero,
    coeff_eq_zero_of_natDegree_lt h, map_zero, zero_mul] at hv
  have hz : p = 0 := leadingCoeff_eq_zero.mp (e.injective (hv.trans (map_zero e).symm))
  simp [hz] at h

end
end BCMacdonald.Ward

/-! Regularity at zero and infinity for both completed moment families. -/
namespace BCMacdonald.Generic
open Ward
noncomputable section

def BoundedMoment (z : K) (i : ColShape) (M : RatFunc K) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ 2*i.size ∧
    algebraMap (Polynomial K) (RatFunc K) p =
      algebraMap (Polynomial K) (RatFunc K) (rankDenPoly q t z (diagramCells i.row i.size)) * M

theorem bounded_of_star {b : Fin 4 → K} (hb : ∀ j, b j ≠ 0)
    (x : ℕ → K) (i : ColShape) (z : K) (hz : (∏ j, b j)/t^2 = z)
    (M : RatFunc K)
    (he : rankMoment (s := sqrtQ) (q := q) (t := t) (b := b)
      rfl ground_independent hb x i = M) (hs : momentStar M = M) :
    BoundedMoment z i M := by
  obtain ⟨p,hp⟩ := rank_box_certificate (s := sqrtQ) (q := q) (t := t) (b := b)
    rfl ground_independent hb i x
  rw [rank_tupleOmega, hz, ← rankDenPoly_apply] at hp
  subst M
  refine ⟨p, ?_, hp⟩
  have hd := rankStar_degree groundStar groundStar_twice p _ (rankDenPoly_const q t z _) _ hp hs
  exact hd.trans ((rankDenPoly_degree q t z _).trans (by rw [ColShape.card]))

theorem momentB_bounded (i : ColShape) : BoundedMoment (q/t) i (momentB i) := by
  refine bounded_of_star (b := boundaryB) boundaryB_ne 1 i _ ?_ _ rfl (momentB_star i)
  rw [boundaryB_prod]
  field_simp [parameters.t_ne]

theorem momentC_bounded (i : ColShape) : BoundedMoment q i (momentC i) := by
  refine bounded_of_star (b := boundaryC) boundaryC_ne 0 i _ ?_ _ rfl (momentC_star i)
  rw [boundaryC_prod]
  field_simp [parameters.t_ne]

end
end BCMacdonald.Generic
