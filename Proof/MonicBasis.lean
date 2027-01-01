import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Proof.BoxSpectrum
import Proof.ElementaryBasis

/-! Lexicographic order on rows, with a finite induction index
inside each weight. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

def colLex (d : ℕ →₀ ℕ) := toLex (colRow d)

theorem colSize_finite (n : ℕ) : {d | colSize d ≤ n}.Finite := by
  let S := {d | colSize d ≤ n}
  let f : S → Fin n → Fin (n+1) := fun d i =>
    ⟨colRow d.val i, Nat.lt_succ_of_le ((colRow_antitone _ (Nat.zero_le _)).trans
      ((Nat.le.intro (colSize_split d.val).symm).trans d.property))⟩
  have hi : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    apply colRow_injective
    funext j
    by_cases hj : j < n
    · exact congrArg Fin.val (congrFun h ⟨j,hj⟩)
    · rw [colRow_padding _ _ (d.property.trans (le_of_not_gt hj)),
        colRow_padding _ _ (e.property.trans (le_of_not_gt hj))]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hi)

def colBelow (d : ℕ →₀ ℕ) := {e | colSize e = colSize d ∧ colLex e < colLex d}

theorem colBelow_finite (d : ℕ →₀ ℕ) : (colBelow d).Finite :=
  (colSize_finite (colSize d)).subset (fun _ h => le_of_eq h.1)

theorem colBelow_lt {d e : ℕ →₀ ℕ} (h : e ∈ colBelow d) :
    (colBelow e).ncard < (colBelow d).ncard := by
  refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (colBelow_finite d)
  · intro j hj
    exact ⟨hj.1.trans h.1, hj.2.trans h.2⟩
  · intro he
    exact lt_irrefl _ (he h).2

theorem colLex_tail {d e : ℕ →₀ ℕ} (he : colRow e 0 = colRow d 0)
    (ht : colLex (colTailD e) < colLex (colTailD d)) : colLex e < colLex d := by
  obtain ⟨i,hi,hl⟩ := ht
  refine ⟨i+1, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact he
    | succ j =>
      change colRow e (j+1) = colRow d (j+1)
      rw [colRow_succ, colRow_succ]
      exact hi _ (Nat.lt_of_succ_lt_succ hj)
  · change colRow e (i+1) < colRow d (i+1)
    rw [colRow_succ, colRow_succ]
    exact hl

theorem colEntry_lex {F : Type*} [Field F] [CharZero F] {v : F} (hv : v ≠ 1)
    (u : F) (d e : ℕ →₀ ℕ) (hne : e ≠ d) (h : colEntry u v d e ≠ 0) : colLex e < colLex d := by
  induction d using WellFounded.induction (measure colSize).wf generalizing e with
  | h d ih =>
    rcases (colEntry_first_le hv u h).eq_or_lt with he|hl
    · have hd : d ≠ 0 := by
        intro hz
        subst d
        have := colRow_pos hne
        rw [show colRow 0 0 = 0 by simp [colRow]] at he
        omega
      have htail : colTailD e ≠ colTailD d := fun ht => hne (colTailD_unique ht he)
      apply colLex_tail he
      apply ih _ (colTailD_lt hd) _ htail
      intro hz
      apply h
      rw [colEntry_block hv u he, hz]
      simp [Module.Basis.coord_apply, htail]
    · exact ⟨0,fun j hj => False.elim (Nat.not_lt_zero _ hj),hl⟩

end
end BCMacdonald.Ward

/-! Simultaneous scaling of power sums and the vertex variable.
The zero mode preserves every homogeneous weight. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem vertexShift_dilate_coeff (u a : F) (f : MvPolynomial ℕ F) (j : ℕ) :
    (vertexShift u (dilate a f)).coeff j =
      C (a^j) * dilate a ((vertexShift u f).coeff j) := by
  apply MvPolynomial.funext
  intro x
  let y := fun k : ℕ => a^(k+1)*x k
  have he : (vertexShift u (dilate a f)).map (eval x) =
      ((vertexShift u f).map (eval y)).comp (Polynomial.C a * Polynomial.X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro z _
    rw [Set.mem_setOf, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_map, eval_vertexShift, Polynomial.eval_map,
      eval_vertexShift, eval_dilate]
    congr 2
    funext k
    simp only [replaceLetter, y, mul_pow]
    ring
  have hc := congrArg (fun p : Polynomial F => p.coeff j) he
  rw [map_mul, eval_C, eval_dilate]
  simpa only [coeff_comp_linear, Polynomial.coeff_map, y] using hc

theorem vertex_zero_dilate (u v a : F) (f : MvPolynomial ℕ F) :
    dilate a (vertexMode u v 0 f) = vertexMode u v 0 (dilate a f) := by
  let n := (vertexShift u f).natDegree + (vertexShift u (dilate a f)).natDegree + 1
  rw [vertexMode_range u v 0 f (n := n) (by unfold n; omega),
    vertexMode_range u v 0 _ (n := n) (by unfold n; omega), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show modeFactor v 0 j = vertexA v j by simp [modeFactor], map_mul,
    vertexA_dilate, vertexShift_dilate_coeff]
  ring

theorem vertex_zero_weight (u v : F) {p : MvPolynomial ℕ F} {n : ℕ}
    (h : HasWeight p n) : HasWeight (vertexMode u v 0 p) n := by
  intro x a
  rw [← eval_dilate, vertex_zero_dilate, h.dilate_eq, smul_eq_C_mul, vertexMode_scale,
    map_mul, eval_C]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

theorem ordinaryE_weight (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    HasWeight (ordinaryE F n) n := by
  intro x a
  rw [eval_ordinaryE, eval_ordinaryE]
  have hscale (d : ℕ) : elementary (fun k => a^(k+1)*x k) d =
      a^d * elementary x d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d = 0
      · simp [hd, elementary]
      have hsum :
          (∑ ij ∈ Finset.antidiagonal d,
            if h : ij.1 < d then (-1:F)^ij.1 *
              elementary (fun k => a^(k+1)*x k) ij.1 *
              (fun k => a^(k+1)*x k) (ij.2-1) else 0) =
          a^d * ∑ ij ∈ Finset.antidiagonal d,
            if h : ij.1 < d then (-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1) else 0 := by
        calc
          (∑ ij ∈ Finset.antidiagonal d,
              if h : ij.1 < d then (-1:F)^ij.1 *
                elementary (fun k => a^(k+1)*x k) ij.1 *
                (fun k => a^(k+1)*x k) (ij.2-1) else 0) =
            ∑ ij ∈ Finset.antidiagonal d, a^d *
              (if h : ij.1 < d then (-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1) else 0) := by
                apply Finset.sum_congr rfl
                intro ij hij
                by_cases hi : ij.1 < d
                · rw [dif_pos hi, dif_pos hi, ih ij.1 hi]
                  have hsum := Finset.mem_antidiagonal.mp hij
                  have hidx : (ij.2-1)+1 = ij.2 := by omega
                  dsimp only
                  rw [hidx]
                  have hpow : a^ij.1 * a^ij.2 = a^d := by rw [← pow_add, hsum]
                  calc
                    (-1:F)^ij.1 * (a^ij.1 * elementary x ij.1) * (a^ij.2 * x (ij.2-1)) =
                        (a^ij.1 * a^ij.2) * ((-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1) ) := by ring
                    _ = a^d * ((-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1)) := by rw [hpow]
                · simp [hi]
          _ = (∑ ij ∈ Finset.antidiagonal d,
                if h : ij.1 < d then (-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1) else 0) * a^d := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro ij hij
                  by_cases hi : ij.1 < d
                  · simp [hi]
                    ring
                  · simp [hi]
          _ = a^d * ∑ ij ∈ Finset.antidiagonal d,
                if h : ij.1 < d then (-1:F)^ij.1 * elementary x ij.1 * x (ij.2-1) else 0 := by ring
      rw [Symmetric.elementary, if_neg hd]
      rw [Symmetric.elementary, if_neg hd]
      rw [hsum]
      have hncast : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hncast]

  simp [hscale]

end
end BCMacdonald.Ward

/-! No change in total weight occurs in the triangular action. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem columnBasis_weight (F : Type*) [Field F] [CharZero F] (d : ℕ →₀ ℕ) :
    HasWeight (columnBasis F d) (colSize d) := by
  intro x a
  rw [columnBasis_apply, map_prod, map_prod]
  simp only [map_pow, (ordinaryE_weight F _ x a), mul_pow, ← pow_mul, prod_mul_distrib]
  rw [prod_pow_eq_pow_sum]
  congr 2
  exact sum_congr rfl fun j _ => Nat.mul_comm _ _

theorem colEntry_weight (u v : F) (d e : ℕ →₀ ℕ) (h : colEntry u v d e ≠ 0) :
    colSize e = colSize d := by
  let p := vertexMode u v 0 (columnBasis F d)
  let a := (2:F)
  have he := coord_diagonal (columnBasis F) (dilate a).toLinearMap (fun j => a^colSize j)
    (fun j => (columnBasis_weight F j).dilate_eq a) e p
  change (columnBasis F).coord e (dilate a p) = _ at he
  have hw : HasWeight p (colSize d) := vertex_zero_weight u v (columnBasis_weight F d)
  rw [hw.dilate_eq, map_smul, smul_eq_mul] at he
  have heq : (2:F)^colSize e = (2:F)^colSize d := mul_right_cancel₀ h he.symm
  have heq' : (2:ℕ)^colSize e = (2:ℕ)^colSize d := by exact_mod_cast heq
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective heq'

end
end BCMacdonald.Ward

/-! Type A (7). Strictly lower columns always have equal weight and
a strictly smaller lexicographic row sequence. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {v : F}

def colLower (F : Type*) [Field F] [CharZero F] (d : ℕ →₀ ℕ) :=
  Submodule.span F (columnBasis F '' colBelow d)

def ColTri (A : Module.End F (MvPolynomial ℕ F)) (e : (ℕ →₀ ℕ) → F) : Prop :=
  ∀ d, A (columnBasis F d) - e d • columnBasis F d ∈ colLower F d

theorem vertex_triangular (u : F) (hv : v ≠ 1) :
    ColTri (vertexLinear u v 0) (colEigen u v) := by
  intro d
  apply (columnBasis F).mem_span_image.mpr
  intro j hj
  have hn := Finsupp.mem_support_iff.mp hj
  change (columnBasis F).coord j (vertexMode u v 0 (columnBasis F d) -
    colEigen u v d • columnBasis F d) ≠ 0 at hn
  rw [map_sub, map_smul, smul_eq_mul] at hn
  change colEntry u v d j - _ ≠ 0 at hn
  have hne : j ≠ d := by
    intro he
    subst j
    simp [colEntry_diag hv, Module.Basis.coord_apply] at hn
  have hh : colEntry u v d j ≠ 0 := by
    simpa [Module.Basis.coord_apply, hne] using hn
  exact ⟨colEntry_weight u v d j hh, colEntry_lex hv u d j hne hh⟩

theorem colLower_mono {d j : ℕ →₀ ℕ} (hj : j ∈ colBelow d) :
    colLower F j ≤ colLower F d := by
  apply Submodule.span_mono
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨k,⟨hk.1.trans hj.1, hk.2.trans hj.2⟩,rfl⟩

theorem colLower_single {d j : ℕ →₀ ℕ} (hj : j ∈ colBelow d) :
    columnBasis F j ∈ colLower F d := Submodule.subset_span ⟨_,hj,rfl⟩

theorem colLower_coord {d : ℕ →₀ ℕ} {p : MvPolynomial ℕ F}
    (hp : p ∈ colLower F d) : (columnBasis F).coord d p = 0 := by
  by_contra hn
  have hd : d ∈ colBelow d := (columnBasis F).repr_support_subset_of_mem_span _ hp
    (Finsupp.mem_support_iff.mpr hn)
  exact lt_irrefl _ hd.2

theorem colMonic_coord {d : ℕ →₀ ℕ} {p : MvPolynomial ℕ F}
    (hp : p - columnBasis F d ∈ colLower F d) :
    (columnBasis F).coord d p = 1 := by
  have he := colLower_coord hp
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  simp [Module.Basis.coord_apply]

theorem colEigen_injective {q t : F} (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) : Function.Injective (colEigen q⁻¹ t) := by
  intro d e he
  have hs := vertexEigen_separates h hq1 ht1 (lam := colRow d) (mu := colRow e)
    (n := colSize d) (m := colSize e) he
  apply colRow_injective
  funext i
  have hr (b : ℕ →₀ ℕ) (k : ℕ) :
      (i,k) ∈ diagramCells (colRow b) (colSize b) ↔ k < colRow b i := by
    rw [mem_diagramCells]
    refine ⟨And.right,fun hk => ⟨?_,hk⟩⟩
    by_contra! hle
    rw [colRow_padding _ _ hle] at hk
    omega
  apply le_antisymm
  · by_contra! hlt
    have hh := (hr d _).mpr hlt
    rw [hs, hr] at hh
    exact lt_irrefl _ hh
  · by_contra! hlt
    have hh := (hr e _).mpr hlt
    rw [← hs, hr] at hh
    exact lt_irrefl _ hh

end
end BCMacdonald.Ward

/-! Solve on the smaller columns by induction on the size of the
strict lower set. The inverse never acts on the target eigenline. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {A : Module.End F (MvPolynomial ℕ F)}
  {e : (ℕ →₀ ℕ) → F}

def colGap (A : Module.End F (MvPolynomial ℕ F)) (c : F) : Module.End F (MvPolynomial ℕ F) :=
  c • LinearMap.id - A

omit [CharZero F] in
theorem colGap_apply (A : Module.End F (MvPolynomial ℕ F)) (c : F) (p : MvPolynomial ℕ F) :
    colGap A c p = c • p - A p := rfl

theorem ColTri.solve (h : ColTri A e) (c : F) (d : ℕ →₀ ℕ)
    (hc : ∀ j ∈ colBelow d, c ≠ e j)
    (p : MvPolynomial ℕ F) (hp : p ∈ colLower F d) :
    ∃ y ∈ colLower F d, colGap A c y = p := by
  induction d using WellFounded.induction (measure (fun i => (colBelow i).ncard)).wf
      generalizing p with
  | h d ih =>
    unfold colLower at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      have hj' : ∀ k ∈ colBelow j, c ≠ e k :=
        fun k hk => hc k ⟨hk.1.trans hj.1, hk.2.trans hj.2⟩
      obtain ⟨y,hy,he⟩ := ih j (colBelow_lt hj) hj' _ (h j)
      refine ⟨(c-e j)⁻¹ • (columnBasis F j + y),
        Submodule.smul_mem _ _ (Submodule.add_mem _ (colLower_single hj) (colLower_mono hj hy)), ?_⟩
      rw [map_smul, map_add, he, colGap_apply, sub_add_sub_cancel, ← sub_smul,
        inv_smul_smul₀ (sub_ne_zero.mpr (hc j hj))]
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨y,hy,ey⟩ := h1
      obtain ⟨z,hz,ez⟩ := h2
      exact ⟨y+z, Submodule.add_mem _ hy hz, by rw [map_add, ey, ez]⟩
    | smul a _ _ h1 =>
      obtain ⟨y,hy,ey⟩ := h1
      exact ⟨a • y, Submodule.smul_mem _ _ hy, by rw [map_smul, ey]⟩

theorem ColTri.eigenvector (h : ColTri A e) (hinj : Function.Injective e) (d : ℕ →₀ ℕ) :
    ∃ p, p - columnBasis F d ∈ colLower F d ∧ A p = e d • p := by
  have hc : ∀ j ∈ colBelow d, e d ≠ e j := by
    intro j hj he
    have := hinj he
    subst j
    exact lt_irrefl _ hj.2
  obtain ⟨y,hy,he⟩ := h.solve (e d) d hc _ (h d)
  refine ⟨columnBasis F d + y, by simpa using hy, ?_⟩
  rw [map_add, smul_add]
  rw [colGap_apply] at he
  rw [← eq_sub_iff_add_eq.mp he.symm]
  abel

theorem ColTri.stable (h : ColTri A e) (d : ℕ →₀ ℕ)
    {p : MvPolynomial ℕ F} (hp : p ∈ colLower F d) :
    A p ∈ colLower F d := by
  suffices colLower F d ≤ (colLower F d).comap A from this hp
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change A (columnBasis F j) ∈ colLower F d
  have hh := colLower_mono hj (h j)
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (colLower_single hj))).mp hh

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

theorem monic_columns_span {F : Type*} [Field F] [CharZero F]
    {p : (ℕ →₀ ℕ) → MvPolynomial ℕ F}
    (h : ∀ d, p d - columnBasis F d ∈
      Submodule.span F (columnBasis F '' colBelow d)) :
    Submodule.span F (Set.range p) = ⊤ := by
  have hcol : ∀ d, columnBasis F d ∈ Submodule.span F (Set.range p) := by
    intro d
    induction d using WellFounded.induction
        (measure (fun d : ℕ →₀ ℕ => (colBelow d).ncard)).wf with
    | h d ih =>
      have hsmall : Submodule.span F (columnBasis F '' colBelow d) ≤
          Submodule.span F (Set.range p) := by
        apply Submodule.span_le.mpr
        rintro x ⟨e, he, rfl⟩
        exact ih e (colBelow_lt he)
      have hpd : p d ∈ Submodule.span F (Set.range p) :=
        Submodule.subset_span ⟨d, rfl⟩
      have hdiff : p d - columnBasis F d ∈ Submodule.span F (Set.range p) :=
        hsmall (h d)
      have := (Submodule.span F (Set.range p)).sub_mem hpd hdiff
      simpa using this
  apply top_unique
  rw [← (columnBasis F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨d, rfl⟩
  exact hcol d

end
end BCMacdonald.Ward

/-! A monic eigenbasis, with no choice of ordering between different
weights. Existence is by finite lower-set inversion. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {A : Module.End F (MvPolynomial ℕ F)}
  {e : (ℕ →₀ ℕ) → F}

theorem ColTri.eigenbasis (h : ColTri A e) (hi : Function.Injective e) :
    ∃ P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F),
      (∀ d, P d - columnBasis F d ∈ colLower F d) ∧ (∀ d, A (P d) = e d • P d) := by
  choose p hp he using h.eigenvector hi
  have hn (i) : p i ≠ 0 := by
    intro hz
    have hu := colMonic_coord (hp i)
    rw [hz, map_zero] at hu
    exact zero_ne_one hu
  have hl := A.eigenvectors_linearIndependent' e hi p
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (he i), hn i⟩)
  let P := Module.Basis.mk hl (monic_columns_span hp).ge
  have hh (i) : P i = p i := Module.Basis.mk_apply _ _ _
  exact ⟨P,fun i => by rw [hh]; exact hp i,fun i => by rw [hh]; exact he i⟩

theorem colMonic_weight {p : MvPolynomial ℕ F} {d : ℕ →₀ ℕ}
    (h : p - columnBasis F d ∈ colLower F d) : HasWeight p (colSize d) := by
  intro x a
  let L : Module.End F (MvPolynomial ℕ F) := colGap (dilate a).toLinearMap (a^colSize d)
  have he (j) (hj : colSize j = colSize d) : L (columnBasis F j) = 0 := by
    change a^colSize d • columnBasis F j - dilate a (columnBasis F j) = 0
    rw [(columnBasis_weight F j).dilate_eq, hj, sub_self]
  have hs : colLower F d ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact he j hj.1
  have hz : L (p - columnBasis F d) = 0 := hs h
  rw [map_sub, he d rfl, sub_zero] at hz
  change a^colSize d • p - dilate a p = 0 at hz
  rw [← eval_dilate, ← sub_eq_zero.mp hz, smul_eq_C_mul, map_mul, eval_C]

theorem colMonic_empty {p : MvPolynomial ℕ F}
    (h : p - columnBasis F 0 ∈ colLower F 0) : p = 1 := by
  have hl : colBelow 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    have hz : colSize j = 0 := hj.1.trans (by simp [colSize])
    by_cases h0 : j = 0
    · subst j
      exact lt_irrefl _ hj.2
    exact (colSize_pos h0).ne' hz
  simpa [colLower, hl, columnBasis_empty, sub_eq_zero] using h

theorem ColTri.monic_action (h : ColTri A e) {p : MvPolynomial ℕ F} {d : ℕ →₀ ℕ}
    (hp : p - columnBasis F d ∈ colLower F d) :
    (columnBasis F).coord d (A p) = e d := by
  have hu := colLower_coord (h.stable d hp)
  have hv := colLower_coord (h d)
  rw [map_sub, map_sub, sub_eq_zero] at hu
  rw [map_sub, sub_eq_zero] at hv
  rw [hu, hv, map_smul]
  simp [Module.Basis.coord_apply]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

variable {F M I : Type*} [Field F] [AddCommGroup M] [Module F M]

theorem diagonal_commuting_line (P : Module.Basis I F M) (A B : Module.End F M)
    (e : I → F) (he : ∀ i, A (P i) = e i • P i) (hi : Function.Injective e)
    (h : ∀ p, A (B p) = B (A p)) (i : I) :
    ∃ c : F, B (P i) = c • P i := by
  classical
  let c := P.coord i (B (P i))
  refine ⟨c, ?_⟩
  apply P.repr.injective
  ext j
  change P.coord j (B (P i)) = P.coord j (c • P i)
  rw [map_smul]
  by_cases hij : j = i
  · subst j
    simp [c, Module.Basis.coord_apply, P.repr_self]
  · have hjne : e j ≠ e i := fun heq => hij (hi heq)
    have hcomm := h (P i)
    rw [he i] at hcomm
    have hcoord := coord_diagonal P A e he j (B (P i))
    rw [hcomm, map_smul] at hcoord
    rw [map_smul] at hcoord
    have hz : P.coord j (B (P i)) = 0 := by
      have hzero : (e j - e i) * P.coord j (B (P i)) = 0 := by
        have hcoord' : e i * P.coord j (B (P i)) =
            e j * P.coord j (B (P i)) := by simpa [smul_eq_mul] using hcoord
        rw [sub_mul]
        exact sub_eq_zero.mpr hcoord'.symm
      rcases mul_eq_zero.mp hzero with heq | hz
      · exact (hjne (sub_eq_zero.mp heq)).elim
      · exact hz
    simp [Module.Basis.coord_apply, P.repr_self, hij, hz]

end BCMacdonald.Ward

/-! The order used for deletion is containment of diagrams. It is
different from the order on multiplicities of column heights. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

structure ColShape where
  mult : ℕ →₀ ℕ

namespace ColShape

def index : (ℕ →₀ ℕ) ≃ ColShape where
  toFun := mk
  invFun := mult
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Zero ColShape := ⟨mk 0⟩

def row (d : ColShape) := colRow d.mult
def size (d : ColShape) := colSize d.mult

theorem row_injective : Function.Injective row :=
  colRow_injective.comp index.symm.injective

instance : PartialOrder ColShape := PartialOrder.lift row row_injective

theorem finite_size (n : ℕ) : {d : ColShape | size d ≤ n}.Finite := by
  apply ((colSize_finite n).image index).subset
  exact fun d hd => ⟨d.mult,hd,rfl⟩

theorem row_antitone (d : ColShape) : Antitone d.row := colRow_antitone _

theorem padding (d : ColShape) (j : ℕ) (h : d.size ≤ j) : d.row j = 0 := colRow_padding _ _ h

theorem origin (d : ColShape) (hd : d ≠ 0) : (0,0) ∈ diagramCells d.row d.size := by
  have hn : d.mult ≠ 0 := fun h => hd (index.symm.injective h)
  exact mem_diagramCells.mpr ⟨colSize_pos hn,colRow_pos hn⟩

theorem card (d : ColShape) : (diagramCells d.row d.size).card = d.size :=
  colDiagram_card d.mult

theorem cell_iff (d : ColShape) (i j : ℕ) :
    (i,j) ∈ diagramCells d.row d.size ↔ j < d.row i := by
  rw [mem_diagramCells]
  refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
  by_contra! h
  rw [padding d i h] at hj
  omega

theorem cells_mono : Monotone fun d : ColShape => diagramCells d.row d.size := by
  intro d e h
  change d.row ≤ e.row at h
  rintro ⟨i,j⟩ hij
  exact (cell_iff e i j).mpr (((cell_iff d i j).mp hij).trans_le (h i))

theorem cells_le (d e : ColShape)
    (h : diagramCells e.row e.size ⊆ diagramCells d.row d.size) : e ≤ d := by
  change e.row ≤ d.row
  intro i
  by_contra! hlt
  exact lt_irrefl _ ((cell_iff d i _).mp (h ((cell_iff e i _).mpr hlt)))

end ColShape
end
end BCMacdonald.Ward

/-! Simple spectrum fixes each monic eigenvector uniquely, and a
commuting triangular operator has the prescribed second diagonal. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {A B : Module.End F (MvPolynomial ℕ F)}
  {e g : (ℕ →₀ ℕ) → F} {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}

theorem monic_eigen_unique (he : ∀ i, A (P i) = e i • P i)
    (hi : Function.Injective e) (hP : ∀ i, P i - columnBasis F i ∈ colLower F i)
    (d : ℕ →₀ ℕ) {p : MvPolynomial ℕ F} (hp : p - columnBasis F d ∈ colLower F d)
    (h : A p = e d • p) : p = P d := by
  classical
  let c := P.coord d p
  have heq : p = c • P d := by
    apply P.repr.injective
    ext j
    change P.coord j p = P.coord j (c • P d)
    rw [map_smul]
    by_cases hj : j = d
    · subst j
      simp [c, Module.Basis.coord_apply]
    have hz := coord_diagonal P A e he j p
    rw [h, map_smul, smul_eq_mul] at hz
    have hc : P.coord j p = 0 := by
      exact (mul_eq_zero.mp (show (e d - e j) * P.coord j p = 0 by
        rw [sub_mul, hz, sub_self])).resolve_left (sub_ne_zero.mpr (hi.ne (Ne.symm hj)))
    simp [hc, Module.Basis.coord_apply, hj]
  have hc := colMonic_coord hp
  rw [heq, map_smul, smul_eq_mul, colMonic_coord (hP d), mul_one] at hc
  rw [heq, hc, one_smul]

theorem monic_eigen_second (he : ∀ i, A (P i) = e i • P i)
    (hi : Function.Injective e) (hP : ∀ i, P i - columnBasis F i ∈ colLower F i)
    (ht : ColTri B g) (hc : ∀ p, A (B p) = B (A p)) (d : ℕ →₀ ℕ) :
    B (P d) = g d • P d := by
  obtain ⟨c,hc'⟩ := diagonal_commuting_line P A B e he hi hc d
  have hv := ht.monic_action (hP d)
  rw [hc', map_smul, smul_eq_mul, colMonic_coord (hP d), mul_one] at hv
  rw [hc', hv]

theorem monic_typeA_basis {q t : F} (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) :
    ∃! P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F),
      (∀ d, P d - columnBasis F d ∈ colLower F d) ∧
      (∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d) := by
  have hi := colEigen_injective h hq1 ht1
  obtain ⟨P,hP,he⟩ := (vertex_triangular q⁻¹ ht1).eigenbasis hi
  refine ⟨P,⟨hP,he⟩,?_⟩
  rintro Q ⟨hQ,hq⟩
  apply DFunLike.ext
  exact fun d => monic_eigen_unique he hi hP d (hQ d) (hq d)

end
end BCMacdonald.Ward

/-! The additional letter takes its degree from the original weight. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [Infinite F] {P : Module.Basis I F (MvPolynomial ℕ F)}
  {wt : I → ℕ} {a : F}

theorem letter_coord_weight (hw : ∀ i, HasWeight (P i) (wt i))
    (ha : Function.Injective (fun n : ℕ => a^n))
    (i j : I) (k : ℕ) (hj : P.coord j ((letterShift (P i)).coeff k) ≠ 0) :
    wt j + k = wt i := by
  let f := (letterShift (P i)).coeff k
  have he : a^k • dilate a f = a^wt i • f := by
    apply MvPolynomial.funext
    intro x
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_dilate]
    exact letter_coeff_weight (hw i) k x a
  have hd := coord_diagonal P (dilate a).toLinearMap (fun j => a^wt j)
    (fun j => (hw j).dilate_eq a) j f
  change P.coord j (dilate a f) = _ at hd
  have hc := congrArg (P.coord j) he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd, ← mul_assoc, mul_comm (a^k),
    ← pow_add] at hc
  exact ha (mul_right_cancel₀ hj hc)

theorem letter_coord_self_zero (hw : ∀ i, HasWeight (P i) (wt i))
    (ha : Function.Injective (fun n : ℕ => a^n))
    (i : I) (k : ℕ) (hk : 0 < k) : P.coord i ((letterShift (P i)).coeff k) = 0 := by
  by_contra hn
  have hh := letter_coord_weight hw ha i i k hn
  omega

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

theorem boxSlice_of_spectral {F I M : Type*} [Field F] [Preorder I]
    [AddCommGroup M] [Module F M]
    {P : Module.Basis I F M} {A : Module.End F M} {e : I → F} {wt : I → ℕ}
    (he : ∀ i, A (P i) = e i • P i) (hinj : Function.Injective e)
    {i : I} {k : ℕ} {p : M} (h0 : P.coord i p = 0)
    (hx : e i • p - A p ∈ boxSlice F P wt i k) :
    p ∈ boxSlice F P wt i k := by
  apply P.mem_span_image.mpr
  intro j hj
  have hpj : P.coord j p ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact hpj h0
  have heji : e i - e j ≠ 0 := sub_ne_zero.mpr fun h => hji (hinj h.symm)
  have hqj : P.coord j (e i • p - A p) ≠ 0 := by
    rw [map_sub, map_smul, coord_diagonal P A e he]
    rw [smul_eq_mul, ← sub_mul]
    exact mul_ne_zero heji hpj
  have hqmem : e i • p - A p ∈
      Submodule.span F (P '' {j | j ≤ i ∧ wt j + k = wt i}) := by
    exact hx
  have hsubset := P.repr_support_subset_of_mem_span _ hqmem
  exact hsubset (Finsupp.mem_support_iff.mpr hqj)

end
end BCMacdonald.Ward

/-! Type A (11). The eigenvalue at the original diagram is excluded
from each positive letter coefficient by weight. Solve only for
support, without computing individual branching coefficients. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I] {u v a : F}
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ} {e : I → F}

theorem letter_spectral_rec (hv : v ≠ 1) {f : MvPolynomial ℕ F} {b : F}
    (h : vertexMode u v 0 f = b • f) (l : ℕ) :
    b • (letterShift f).coeff l - vertexMode u v 0 ((letterShift f).coeff l) =
      (1-v) • ∑ k ∈ range l, vertexMode u v (k+1) ((letterShift f).coeff (l-(k+1))) := by
  have he := letter_vertex_low hv u f l
  rw [h, smul_eq_C_mul, map_mul, letterShift_C, Polynomial.coeff_C_mul] at he
  rw [smul_eq_C_mul, he, add_sub_cancel_left, smul_eq_C_mul]

theorem letter_spectral_slice (hv : v ≠ 1) (ha : Function.Injective fun n : ℕ => a^n)
    (hw : ∀ i, HasWeight (P i) (wt i))
    (he : ∀ i, vertexMode u v 0 (P i) = e i • P i)
    (hi : Function.Injective e)
    (hd : ∀ k, Deletes P wt k (vertexLinear u v k)) (i : I) (l : ℕ) :
    (letterShift (P i)).coeff l ∈ boxSlice F P wt i l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hz : l = 0
    · rw [hz, letterShift_zero]
      exact boxSlice_self F P wt i
    refine boxSlice_of_spectral (A := vertexLinear u v 0) he hi
      (letter_coord_self_zero hw ha i l (Nat.pos_of_ne_zero hz)) ?_
    change e i • _ - vertexMode u v 0 _ ∈ _
    rw [letter_spectral_rec hv (he i)]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro k hk
    have hkl := mem_range.mp hk
    have hh := (hd (k+1)).map_slice i (ih (l-(k+1)) (by omega))
    rw [Nat.sub_add_cancel (by omega : k+1 ≤ l)] at hh
    exact hh

omit [CharZero F] in
theorem branch_of_letter_slices
    (hs : ∀ i l, (letterShift (P i)).coeff l ∈ boxSlice F P wt i l) :
    BranchAtOne P wt := by
  classical
  intro i
  let p := ∑ l ∈ range ((letterShift (P i)).natDegree+1), (letterShift (P i)).coeff l
  have hm : p ∈ Submodule.span F (P '' {j | j ≤ i ∧ wt j ≤ wt i}) := by
    apply Submodule.sum_mem
    intro l _
    refine Submodule.span_mono ?_ (hs i l)
    rintro _ ⟨j,⟨hj,hw⟩,rfl⟩
    exact ⟨j,⟨hj,by omega⟩,rfl⟩
  refine ⟨(P.repr p).support, P.repr p, fun j hj => P.repr_support_subset_of_mem_span _ hm hj, ?_⟩
  intro x
  have hp : eval (x + Alphabet.letter 1) (P i) = eval x p := by
    rw [letter_sum_eval x 1 (P i) le_rfl]
    simp only [p, map_sum, one_pow, mul_one]
  rw [hp]
  have hr : ∑ j ∈ (P.repr p).support, P.repr p j • P j = p := by
    have hu := P.repr_symm_apply (P.repr p)
    rw [P.repr.symm_apply_apply, Finsupp.linearCombination_apply] at hu
    exact hu.symm
  apply_fun eval x at hr
  rw [← hr]
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C]

end
end BCMacdonald.Ward

/-! The two type A records follow from a homogeneous joint eigenbasis
and the double commutator. Branching is a conclusion in this theorem. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [PartialOrder I] {q t : F}
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ}
  {lam : I → ℕ → ℕ} {cut : I → ℕ}

theorem vertexData_of_bracket [DecidableEq F] (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) (hw : ∀ i, HasWeight (P i) (wt i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (hs : ∀ i j, diagramCells (lam j) (cut j) ⊆ diagramCells (lam i) (cut i) → j ≤ i)
    (hA : ∀ i, vertexMode q⁻¹ t 0 (P i) = vertexEigen q⁻¹ t (lam i) (cut i) • P i)
    (hB : ∀ i, vertexMode q t⁻¹ 0 (P i) = vertexEigen q t⁻¹ (lam i) (cut i) • P i)
    (hcomm : ∀ f, opBracket (vertexLinear q t⁻¹ 0)
      (opBracket (vertexLinear q⁻¹ t 0) (pderiv 0).toLinearMap) f =
        ((1-t)*(q⁻¹-1)*((1-t⁻¹)*(q-1))) • pderiv 0 f)
    (htail : ∀ i j, cut i ≤ j → lam i j = 0) :
    VertexData P wt lam cut q⁻¹ t ∧ VertexData P wt lam cut q t⁻¹ := by
  have ha : Function.Injective (fun n : ℕ => q^n) := by
    intro m n he
    have hh : boxMon q t (m,0) = boxMon q t (n,0) := by simp [boxMon, he]
    have hm := congrArg Prod.fst ((boxMon_independent h).injective hh)
    change (m : ℤ) = (n : ℤ) at hm
    exact_mod_cast hm
  let e := fun i => vertexEigen q⁻¹ t (lam i) (cut i)
  have hi : Function.Injective e := by
    intro i j he
    have heq := vertexEigen_separates h hq1 ht1 (lam := lam i) (mu := lam j)
      (n := cut i) (m := cut j) he
    exact le_antisymm (hs j i (by rw [heq])) (hs i j (by rw [heq]))
  have hd := vertex_modes_of_bracket h hq1 ht1 hw hc hs hA hB hcomm
  have hb : BranchAtOne P wt := branch_of_letter_slices
    (letter_spectral_slice ht1 ha hw hA hi (fun k => (hd k).1))
  have ht : t ≠ 0 := h.ne_zero 1
  exact ⟨vertexData_of_zero ht ht1 hw hb htail hA,
    vertexData_of_zero (inv_ne_zero ht) (by simpa using ht1) hw hb htail hB⟩

end
end BCMacdonald.Ward
