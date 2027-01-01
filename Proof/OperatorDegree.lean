import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Proof.Extraction

/-! Filtration of every vertex block on the fixed type A basis.
Neither the level nor the shift must match the basis parameters. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I]
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ} {a : F}

theorem BranchAtOne.mode_weight (hb : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (ha : Function.Injective (fun n : ℕ => a^n))
    (i : I) (u v : F) (k n : ℕ) (hin : wt i ≤ n) :
    vertexMode u v k (P i) ∈ weightSpace P wt n := by
  rw [vertexMode_range u v k (P i) (Nat.lt_succ_self _)]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : k ≤ j
  · rw [modeFactor, if_pos hj]
    have hm : boxSlice F P wt i j ≤ (weightSpace P wt n).comap
        (LinearMap.mulLeft F (vertexA v (j-k))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, ⟨_, hl⟩, rfl⟩
      exact ((vertexA_weight v (j-k)).product (hw l)).mem_weightSpace hw ha (by omega)
    exact hm (hb.shift_slice hw i u j)
  · rw [modeFactor, if_neg hj, zero_mul]
    exact Submodule.zero_mem _

theorem BranchAtOne.block_weight (hb : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (ha : Function.Injective (fun n : ℕ => a^n))
    (i : I) (u v w : F) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) :
    vertexBlock u v w s c (P i) ∈ weightSpace P wt (wt i) := by
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  have hm : boxSlice F P wt i r.2 ≤ (weightSpace P wt (wt i)).comap
      (vertexLinear u v (r.1+r.2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, ⟨_, hl⟩, rfl⟩
    exact hb.mode_weight hw ha l u v (r.1+r.2) (wt i) (by omega)
  exact hm (hb.shift_slice hw i w r.2)

end
end BCMacdonald.Ward

/-! Any functional on finitely many Laurent coefficients can be
implemented by evaluations outside the cancelled divisor. -/
namespace BCMacdonald.Ward
open Finset Polynomial
noncomputable section

variable {F : Type*} [Field F] [Infinite F]

theorem avoid_poles (q : F) (n : ℕ) :
    ∃ r : Finset F, r.card = n ∧ ∀ z ∈ r, z ≠ 0 ∧ z^2 ≠ q := by
  have hn : (X^2-C q : Polynomial F) ≠ 0 := by
    intro he
    have := congrArg (fun p : Polynomial F => p.coeff 2) he
    simp [coeff_X_pow] at this
  obtain ⟨r, hr, hc⟩ := ((Set.finite_singleton (0:F)).union
    (Polynomial.finite_setOf_isRoot hn)).infinite_compl.exists_subset_card_eq n
  refine ⟨r, hc, fun z hz => ?_⟩
  have hh := hr hz
  simpa [Polynomial.IsRoot, sub_eq_zero] using hh

theorem interpolate_laurent (q : F) (s : Finset ℤ) (A : ℤ → F) :
    ∃ (r : Finset F) (c : F → F), (∀ z ∈ r, z ≠ 0 ∧ z^2 ≠ q) ∧
      ∀ k ∈ s, (∑ z ∈ r, c z * z^k) = A k := by
  let N := s.sup Int.natAbs
  let d := fun k : ℤ => (k+(N:ℤ)).toNat
  obtain ⟨r, hr, hz⟩ := avoid_poles q (s.sup d + 1)
  have he (j : ℕ) (hj : j ∈ s.image d) : j < r.card := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    rw [hr]
    exact Nat.lt_succ_of_le (le_sup (f := d) hk)
  obtain ⟨c, hc⟩ := weighted_letters r (fun z h => (hz z h).1)
    (s.image d) he (fun j => A ((j:ℤ)-N))
  refine ⟨r, fun z => c z * z^(N+1), hz, fun k hk => ?_⟩
  have ha : k.natAbs ≤ N := le_sup (f := Int.natAbs) hk
  have hd : (d k : ℤ) = k+N := Int.toNat_of_nonneg (by omega)
  have hl := hc (d k) (mem_image_of_mem d hk)
  rw [hd, add_sub_cancel_right] at hl
  refine Eq.trans (sum_congr rfl fun z h => ?_) hl
  rw [mul_assoc, ← zpow_natCast z (N+1), ← zpow_add₀ (hz z h).1, ← zpow_natCast z (d k+1)]
  congr 2
  omega

theorem interpolate_extract (q : F) (s : Finset ℤ) (A : ℤ → F) :
    ∃ (r : Finset F) (c : F → F), (∀ z ∈ r, z ≠ 0 ∧ z^2 ≠ q) ∧
      ∀ h : ℤ →₀ F, h.support ⊆ s →
        extractMode h A = ∑ z ∈ r, c z * laurentAt h z := by
  obtain ⟨r, c, hz, hc⟩ := interpolate_laurent q s A
  refine ⟨r, c, hz, fun h hh => ?_⟩
  simp only [extractMode, laurentAt, Finsupp.sum, mul_sum]
  rw [sum_comm (s := r)]
  refine sum_congr rfl fun k hk => ?_
  rw [← hc k (hh hk), mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end BCMacdonald.Ward

/-! Interpolate the cancelled Laurent numerator at ordinary good
points. No square root or division by t - q is needed. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I]
  {P : I → MvPolynomial ℕ F} {wt : I → ℕ}

theorem BranchAtOne.extract_lower (h : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (i : I) {q : F} (hq : q ≠ 0)
    (b : AddMonoidAlgebra F ℤ) (A : ℤ → F) :
    ∃ R ∈ strictBoxes F P wt i, ∀ x : ℕ → F, eval x R =
      extractMode (b * differenceNumer hq (powerInput x) (P i)) A := by
  obtain ⟨s, hs⟩ := difference_support hq b (P i)
  obtain ⟨r, c, hz, he⟩ := interpolate_extract q s A
  refine ⟨∑ z ∈ r, c z • rootShift q z b (P i), ?_, fun x => ?_⟩
  · apply Submodule.sum_mem
    intro z _
    apply Submodule.smul_mem
    exact Submodule.smul_mem _ _ (h.double_lower hw i q z)
  · rw [he _ (hs x), map_sum]
    refine sum_congr rfl fun z hzr => ?_
    rw [smul_eq_C_mul, map_mul, eval_C, eval_rootShift hq (hz z hzr).1 (hz z hzr).2]

end
end BCMacdonald.Ward

/-! Lemma 2, equation (7), assuming the indicated type A input.
The argument applies also at t=q. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [DecidableEq F] [Preorder I]
  {P : I → MvPolynomial ℕ F} {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ}

theorem operator_lower {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (T a b c d : F) (H : VertexData P wt lam cut q⁻¹ t)
    (G : VertexData P wt lam cut q t⁻¹) (i : I) :
    wardOperator hq t T (fourNumerL a b c d) (P i) -
      boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) • P i ∈ strictBoxes F P wt i := by
  obtain ⟨N, h, hg⟩ := vertexShift_bound q q⁻¹ (P i)
  obtain ⟨M, k, kg⟩ := vertexShift_bound q⁻¹ q (P i)
  have hf := H.block_lower ht h1 i q (range N ×ˢ range N) (by simp; omega)
    (fun r => PowerSeries.coeff r.1 (frontSeries q t a b c d))
  have hb := G.block_lower (inv_ne_zero ht) (mt inv_eq_one.mp h1) i q⁻¹
    (range M ×ˢ range M) (by simp; omega)
    (fun r => PowerSeries.coeff r.1 (backSeries q t T a b c d))
  simp only [front_constant, one_mul] at hf
  simp only [back_constant hq ht] at hb
  obtain ⟨R, hR, he⟩ := H.branch.extract_lower H.homogeneous i hq
    (fourNumerL a b c d) (correctionMode t)
  have hl := (strictBoxes F P wt i).sub_mem ((strictBoxes F P wt i).sub_mem hf hb)
    ((strictBoxes F P wt i).smul_mem T hR)
  refine Eq.mpr (congrArg (fun g => g ∈ strictBoxes F P wt i) ?_) hl
  apply MvPolynomial.funext
  intro x
  have hp := correctedSum_parts (powerInput x) ht h1 T
    (fourNumerL a b c d * differenceNumer hq (powerInput x) (P i))
  rw [infinity_block hq t a b c d x (P i) h hg, origin_block hq ht T a b c d x (P i) k kg,
    ← he] at hp
  rw [map_sub, eval_wardOperator, wardD, modeMap]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hp, boxEigen, ← vertexEigen_box hq ht]
  simp only [map_sub, smul_eq_C_mul, map_mul, eval_C]
  ring

end
end BCMacdonald.Ward

/-! The operator preserves the target weight filtration at every
sample, without a specialized Macdonald eigenvector hypothesis. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I]
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ} {q t : F}

theorem BranchAtOne.operator_weight (hb : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (hp : Function.Injective (fun n : ℕ => q^n))
    (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1) (T a b c d : F) (i : I) :
    ∀ j ∈ (P.repr (wardOperator hq t T (fourNumerL a b c d) (P i))).support,
      wt j ≤ wt i := by
  obtain ⟨N, h, hg⟩ := vertexShift_bound q q⁻¹ (P i)
  obtain ⟨M, k, kg⟩ := vertexShift_bound q⁻¹ q (P i)
  have hf := hb.block_weight hw hp i q⁻¹ t q (range N ×ˢ range N)
    (fun r => PowerSeries.coeff r.1 (frontSeries q t a b c d))
  have hg' := hb.block_weight hw hp i q t⁻¹ q⁻¹ (range M ×ˢ range M)
    (fun r => PowerSeries.coeff r.1 (backSeries q t T a b c d))
  obtain ⟨R, hR, he⟩ := hb.extract_lower hw i hq (fourNumerL a b c d) (correctionMode t)
  let V := weightSpace P wt (wt i)
  have hv : P i ∈ V := Submodule.subset_span ⟨i, show wt i ≤ wt i from le_rfl, rfl⟩
  have hs : strictBoxes F P wt i ≤ V := by
    apply Submodule.span_mono
    exact Set.image_mono (fun _ hj => hj.2.le)
  have hl := V.sub_mem (V.sub_mem (V.sub_mem hf hv)
    (V.sub_mem hg' (V.smul_mem (t*boundaryOmega t T a b c d/q) hv))) (V.smul_mem T (hs hR))
  suffices wardOperator hq t T (fourNumerL a b c d) (P i) ∈ V from
    fun _ hj => P.repr_support_subset_of_mem_span _ this hj
  refine Eq.mpr (congrArg (fun g => g ∈ V) ?_) hl
  apply MvPolynomial.funext
  intro x
  have H := correctedSum_parts (powerInput x) ht h1 T
    (fourNumerL a b c d * differenceNumer hq (powerInput x) (P i))
  rw [infinity_block hq t a b c d x (P i) h hg, origin_block hq ht T a b c d x (P i) k kg,
    ← he] at H
  rw [eval_wardOperator, map_sub, map_sub, show T • R = C T * R by rw [smul_eq_C_mul], map_mul, eval_C]
  exact H

end
end BCMacdonald.Ward

/-! The operator of (4) supplies the rows of (9), conditional on the
type A basis data and nonresonance. Vanishing on all rows remains a
separate problem. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [DecidableEq F] [Preorder I]
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ}
  {e : I} {q t : F}

omit [DecidableEq F] in
theorem wardOperator_one (hq : q ≠ 0) (t T : F) (b : AddMonoidAlgebra F ℤ) :
    wardOperator hq t T b 1 = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_wardOperator, map_zero]
  simpa only [map_one] using wardD_C hq (powerInput x) t T b 1

theorem ward_deleting (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (T a b c d : F) (H : VertexData P wt lam cut q⁻¹ t)
    (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hne : ∀ i, i ≠ e → boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) ≠ 0) :
    DeletingOperator P (wardOperator hq t T (fourNumerL a b c d)) wt
      (fun i => boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i)) e where
  empty := by rw [h0, wardOperator_one]
  lower := operator_lower hq ht h1 T a b c d H G
  ne := hne

theorem existsUnique_wardD (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (T a b c d : F) (H : VertexData P wt lam cut q⁻¹ t)
    (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hne : ∀ i, i ≠ e → boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) ≠ 0) :
    ∃! K : MvPolynomial ℕ F →ₗ[F] F, K 1 = 1 ∧
      ∀ f, K (wardOperator hq t T (fourNumerL a b c d) f) = 0 := by
  simpa only [h0] using
    (ward_deleting hq ht h1 T a b c d H G h0 hne).existsUnique_functional

theorem rows_determine (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (T a b c d : F) (H : VertexData P wt lam cut q⁻¹ t)
    (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hne : ∀ i, i ≠ e → boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) ≠ 0)
    (K : MvPolynomial ℕ F →ₗ[F] F) (hK : K 1 = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ g, K (polynomialRow q t T (fourNumerL a b c d) r g) = 0) :
    K = (ward_deleting hq ht h1 T a b c d H G h0 hne).functional := by
  refine (existsUnique_wardD hq ht h1 T a b c d H G h0 hne).unique
    ⟨hK, annihilates_operator hq _ _ _ K hr⟩ ?_
  simpa only [h0] using
    (ward_deleting hq ht h1 T a b c d H G h0 hne).functional_spec

end
end BCMacdonald.Ward

/-! The density implication of Lemma 3 including variation of the
level. All basis data and diagonal conditions are at the target. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I]
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ}
  {e : I} {q t : F}

def targetPoint (t T a b c d : F) : LevelIndex → F :=
  levelPoint t (fun z => z.elim T ![a,b,c,d])

theorem transfer_levels [DecidableEq F] (hq : q ≠ 0) (ht : t ≠ 0) (h1 : t ≠ 1)
    (hp : Function.Injective (fun n : ℕ => q^n))
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (T a b c d : F)
    (hne : ∀ i, i ≠ e → boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i) ≠ 0)
    (l : Fin 4 → F) (hl : ∀ i, l i ≠ 0) (ha : StringSamples q l)
    (r : ℕ) (hr : 0 < r) (f : MvPolynomial ℕ F) :
    (ward_deleting hq ht h1 T a b c d H G h0 hne).functional
      (polynomialRow q t T (fourNumerL a b c d) r f) = 0 := by
  let y := targetPoint t T a b c d
  have hd : DenseAt (levelSamples q l) y := levelSamples_dense hq ht hp l hl _
  have hy : y ∈ levelDomain F := levelPoint_mem ht h1 _
  let U := fun i x => levelOp hq x (P i)
  refine (ward_deleting hq ht h1 T a b c d H G h0 hne).transfer_on hd hy
    (levelSamples_subset hq hp l) hw U (levelTest q r f)
    (fun i => levelOp_poly hq (P i)) (levelTest_poly q r f) ?_ (fun _ => rfl) ?_
  · intro i x hx
    exact H.branch.operator_weight H.homogeneous hp hq hx.1 hx.2.1 (x (.inr none))
      (x (.inr (some 0))) (x (.inr (some 1))) (x (.inr (some 2))) (x (.inr (some 3))) i
  · intro x hx
    obtain ⟨L, hl', hz, hu⟩ := ha.on_levels hq hx
    exact ⟨L, by rwa [h0], hz r hr f, fun i => hu (P i)⟩

end
end BCMacdonald.Ward

/-! Naturality of the cancelled coefficients under a field embedding. -/
namespace BCMacdonald.Ward
open Symmetric Finset
noncomputable section

variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
  (φ : F →+* E)

theorem map_dual_zero (v : F) (p : ℕ → F) (n : ℕ) :
    φ (dualRow 0 v p n) = dualRow 0 (φ v) (fun k => φ (p k)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, dualRow_base]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := E) |>.mpr hn)
    rw [← map_natCast φ n, ← map_mul, dualRow_newton, map_sum, map_natCast, dualRow_newton]
    refine sum_congr rfl fun i hi => ?_
    have hj := mem_range.mp hi
    rw [map_mul, ih i hj, map_mul]
    simp [Shifts.scale, (Nat.sub_pos_of_lt hj).ne']

theorem map_even_dual (v : F) (p : ℕ → F) (n : ℕ) :
    φ (evenTail v (dualRow 0 v p) n) =
      evenTail (φ v) (dualRow 0 (φ v) (fun k => φ (p k))) n := by
  simp only [evenTail, map_sum, map_mul, map_pow, map_dual_zero]

omit [CharZero F] [CharZero E] in
theorem map_pairCorrection (v : F) (n : ℕ) :
    φ (pairCorrection v n) = pairCorrection (φ v) n := by
  simp [pairCorrection, apply_ite φ]

theorem map_correctedMode {t : F} (ht : t ≠ 0) (h1 : t ≠ 1)
    (p : ℕ → F) (T : F) (k : ℤ) :
    φ (correctedMode p t T k) = correctedMode (fun j => φ (p j)) (φ t) (φ T) k := by
  have ht' : φ t ≠ 0 := fun h => ht (φ.injective (h.trans (map_zero φ).symm))
  have h1' : φ t ≠ 1 := fun h => h1 (φ.injective (h.trans (map_one φ).symm))
  rw [correctedMode_parts p ht h1, correctedMode_parts _ ht' h1']
  cases k with
  | ofNat n =>
    simp [infinityMode, originMode, correctionMode, map_even_dual, map_pairCorrection]
  | negSucc n =>
    cases n <;> simp [infinityMode, originMode, correctionMode, map_even_dual, map_pairCorrection]

end
end BCMacdonald.Ward

/-! A Ward polynomial over the scalar field may be evaluated at the
torus letters in an extension. No torus-dependent test coefficients
are introduced in the process. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F E : Type*} [Field F] [Field E] (φ : F →+* E)

def changeL := AddMonoidAlgebra.mapRangeRingHom ℤ φ

theorem changeL_single (k : ℤ) (c : F) :
    changeL φ (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single k (φ c) :=
  AddMonoidAlgebra.mapRangeRingHom_single φ k c

theorem changeL_lc (c : F) : changeL φ (lc c) = lc (φ c) :=
  changeL_single φ 0 c

theorem changeL_lp (k : ℤ) : changeL φ (lp k) = lp k := by
  rw [lp, changeL_single, map_one]
  rfl

theorem changeL_deleted (p : ℕ → F) (f : MvPolynomial ℕ F) :
    changeL φ (liftDeleted p f) = liftDeleted (fun k => φ (p k)) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [liftDeleted, eval₂Hom_C, changeL_lc, map_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul, map_X]
    simp only [liftDeleted, eval₂Hom_X', map_sub, map_pow, changeL_lc, changeL_lp]

variable [CharZero F] [CharZero E] {t : F}

theorem changeL_modes (ht : t ≠ 0) (h1 : t ≠ 1) (p : ℕ → F) (T : F)
    (l : AddMonoidAlgebra F ℤ) :
    φ (modeMap p t T l) =
      modeMap (fun j => φ (p j)) (φ t) (φ T) (changeL φ l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l m hl hm => simp only [map_add, hl, hm]
  | single k c =>
    change φ (modeMap p t T (AddMonoidAlgebra.single k c)) =
      modeMap _ _ _ (changeL φ (AddMonoidAlgebra.single k c))
    rw [changeL_single, modeMap_single, modeMap_single, map_mul, map_correctedMode φ ht h1]

theorem map_wardRow (ht : t ≠ 0) (h1 : t ≠ 1) (p : ℕ → F) (q T : F)
    (b : AddMonoidAlgebra F ℤ) (r : ℕ) (f : MvPolynomial ℕ F) :
    φ (wardRow p q t T b r f) =
      wardRow (fun j => φ (p j)) (φ q) (φ t) (φ T) (changeL φ b) r (MvPolynomial.map φ f) := by
  simp only [wardRow, changeL_modes φ ht h1, testNumerL, powerNumerL, map_mul, map_sum,
    map_pow, changeL_lc, changeL_lp, changeL_deleted]

theorem map_polynomialRow (ht : t ≠ 0) (h1 : t ≠ 1) (q T : F)
    (b : AddMonoidAlgebra F ℤ) (r : ℕ) (f : MvPolynomial ℕ F) :
    MvPolynomial.map φ (polynomialRow q t T b r f) =
      polynomialRow (φ q) (φ t) (φ T) (changeL φ b) r (MvPolynomial.map φ f) := by
  apply MvPolynomial.funext_set (fun _ => Set.range φ)
    (fun _ => Set.infinite_range_of_injective φ.injective)
  intro x hx
  have he (k : ℕ) : ∃ a : F, φ a = x k := hx k (Set.mem_univ _)
  choose y hy using he
  have hy' : x = φ ∘ y := (_root_.funext hy).symm
  have hp : powerInput (φ ∘ y) = fun j => φ (powerInput y j) := by
    funext j
    cases j <;> simp [powerInput]
  have hv (g : MvPolynomial ℕ F) : eval (φ ∘ y) (MvPolynomial.map φ g) = φ (eval y g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, map_X, eval_X, Function.comp_apply]
  rw [hy', hv, eval_polynomialRow, eval_polynomialRow, hp, map_wardRow φ ht h1]

end
end BCMacdonald.Ward

/-! The zeroth slot in the power sequence is unused. Transfer rows
from the scalar field to a finite alphabet over an extension. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F E κ : Type*} [Field F] [Field E] [CharZero F] [CharZero E]

theorem correctedMode_input {t : F} (ht : t ≠ 0) (h1 : t ≠ 1)
    (p : ℕ → F) (T : F) (k : ℤ) :
    correctedMode (powerInput (fun j => p (j+1))) t T k = correctedMode p t T k := by
  rw [correctedMode_parts _ ht h1, correctedMode_parts _ ht h1]
  cases k with
  | ofNat n => rfl
  | negSucc n => cases n <;> rfl

theorem wardRow_input {t : F} (ht : t ≠ 0) (h1 : t ≠ 1)
    (p : ℕ → F) (q T : F) (b : AddMonoidAlgebra F ℤ) (r : ℕ) (f : MvPolynomial ℕ F) :
    eval (fun j => p (j+1)) (polynomialRow q t T b r f) = wardRow p q t T b r f := by
  rw [eval_polynomialRow, wardRow, wardRow, modeMap, modeMap]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp only [correctedSum, correctedMode_input ht h1]
  rfl

variable [Fintype κ] [DecidableEq κ]

theorem scalar_row_finite (φ : F →+* E) {a : κ × Bool → E}
    {t : F} (ht : t ≠ 0) (h1 : t ≠ 1) (L : PairData a (φ t))
    (q : F) (b : Fin 4 → F) (r : ℕ) (f : MvPolynomial ℕ F) :
    eval (fun j => ps a (j+1)) (MvPolynomial.map φ
      (polynomialRow q t (t ^ Fintype.card κ) (lettersFour b) r f)) =
      (1-φ t) * ∑ i, fourNumer (φ (b 0)) (φ (b 1)) (φ (b 2)) (φ (b 3)) (a i) *
        cancelPower (φ q) (a i) r * deletedTest a (MvPolynomial.map φ f) i *
        (a i)^2 / ((a i)^2-φ t) * weight univ a (φ t) i := by
  rw [map_polynomialRow φ ht h1, map_pow, wardRow_input L.t0 L.t1, ← wardRow_four_finite L]
  simp only [lettersFour, fourNumerL, map_mul, map_one, map_sub, changeL_lc, changeL_lp]

end
end BCMacdonald.Ward
