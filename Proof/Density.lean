import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Proof.Containment

/-! A determinant version of the density argument in Lemma 3.
Only the sampled rows need to be polynomial after clearing local
denominators. Neither the sampled functionals nor the choice of a
basis of their kernels has to specialize. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial Matrix
noncomputable section

variable {F I M σ : Type*} [Field F] [AddCommGroup M] [Module F M]

def DenseAt (S : Set (σ → F)) (y : σ → F) : Prop :=
  ∀ p : MvPolynomial σ F, (∀ x ∈ S, eval x p = 0) → eval y p = 0

theorem DenseAt.singular {S : Set (σ → F)} {y : σ → F} (h : DenseAt S y)
    [Fintype I] [DecidableEq I] (A : Matrix I I (MvPolynomial σ F))
    (ha : ∀ x ∈ S, ∃ v : I → F, v ≠ 0 ∧ A.map (eval x) *ᵥ v = 0) :
    ∃ v : I → F, v ≠ 0 ∧ A.map (eval y) *ᵥ v = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff]
  change ((eval y).mapMatrix A).det = 0
  rw [← RingHom.map_det]
  apply h
  intro x hx
  rw [RingHom.map_det]
  exact Matrix.exists_mulVec_eq_zero_iff.mp (ha x hx)

theorem eval_basis_on (P : Module.Basis I F M) (s : Finset I) (L : M →ₗ[F] F)
    {f : M} (hf : (P.repr f).support ⊆ s) :
    (∑ j : s, P.repr f j * L (P j)) = L f := by
  classical
  have he := P.constr_apply F (fun i => L (P i)) f
  rw [P.constr_self, Finsupp.sum] at he
  change (∑ j ∈ s.attach, P.repr f j * L (P j)) = L f
  rw [sum_attach s (fun j => P.repr f j * L (P j)), he]
  simp only [smul_eq_mul]
  exact (sum_subset hf (fun i _ h => by rw [Finsupp.notMem_support_iff.mp h, zero_mul])).symm

theorem DenseAt.kernel {S : Set (σ → F)} {y : σ → F} (h : DenseAt S y)
    (P : Module.Basis I F M) (s : Finset I) (Z : s → (σ → F) → M)
    (hp : ∀ i, PolyComb (Z i)) (hs : ∀ i x, (P.repr (Z i x)).support ⊆ s)
    (ha : ∀ x ∈ S, ∃ L : M →ₗ[F] F, (∃ i ∈ s, L (P i) ≠ 0) ∧ ∀ i, L (Z i x) = 0) :
    ∃ L : M →ₗ[F] F, (∃ i ∈ s, L (P i) ≠ 0) ∧ ∀ i, L (Z i y) = 0 := by
  classical
  have hc (i j : s) : ∃ p : MvPolynomial σ F, ∀ x, P.repr (Z i x) j = eval x p :=
    (hp i).coordinate (P.coord j)
  choose a he using hc
  let A := Matrix.of a
  have hm (x : σ → F) (L : M →ₗ[F] F) :
      A.map (eval x) *ᵥ (fun j => L (P j)) = fun i => L (Z i x) := by
    funext i
    simp only [mulVec, dotProduct, A, Matrix.map_apply, of_apply, ← he]
    exact eval_basis_on P s L (hs i x)
  obtain ⟨v, hv, hzero⟩ := h.singular A (by
    intro x hx
    obtain ⟨L, ⟨i, hi, hne⟩, hz⟩ := ha x hx
    exact ⟨fun j => L (P j), fun heq => hne (congrFun heq ⟨i,hi⟩), (hm x L).trans (_root_.funext hz)⟩)
  let L := P.constr F (fun i => if hi : i ∈ s then v ⟨i,hi⟩ else 0)
  have hl : (fun j : s => L (P j)) = v := by
    funext j
    simp [L, j.property]
  have hk := hm y L
  rw [hl, hzero] at hk
  refine ⟨L, ?_, fun i => congrFun hk.symm i⟩
  by_contra! hne
  exact hv (hl.symm.trans (_root_.funext fun j => hne j j.property))

end
end BCMacdonald.Ward

/-! Independent positive string lengths and ranks at one level form a
dense family in the five parameters of (2). -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F σ : Type*} [Field F]

theorem dense_grid (s : σ → Set F) (hs : ∀ i, (s i).Infinite) (y : σ → F) :
    DenseAt (Set.pi Set.univ s) y := by
  intro p hp
  have he : p = 0 := MvPolynomial.funext_set s hs
    (fun x hx => (hp x hx).trans (map_zero (eval x)).symm)
  rw [he, map_zero]

theorem dense_avoid (s : σ → Set F) (hs : ∀ i, (s i).Infinite) (y : σ → F)
    {d : MvPolynomial σ F} (hd : d ≠ 0) :
    DenseAt {x ∈ Set.pi Set.univ s | eval x d ≠ 0} y := by
  intro p hp
  have he : p * d = 0 := by
    refine MvPolynomial.funext_set s hs (fun x hx => ?_)
    rw [map_mul, map_zero]
    by_cases hz : eval x d = 0
    · rw [hz, mul_zero]
    · rw [hp x ⟨hx,hz⟩, zero_mul]
  rw [(mul_eq_zero.mp he).resolve_right hd, map_zero]

def stringSets (q t : F) (c : Fin 4 → F) : Option (Fin 4) → Set F
  | none => Set.range (fun n : ℕ => t^(n+1))
  | some i => Set.range (fun k : ℕ => c i * q^(k+1))

theorem stringSets_infinite {q t : F}
    (hq : Function.Injective (fun n : ℕ => q^n))
    (ht : Function.Injective (fun n : ℕ => t^n))
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    ∀ i, (stringSets q t c i).Infinite := by
  rintro (_|i)
  · exact Set.infinite_range_of_injective (fun _ _ h => Nat.succ.inj (ht h))
  · exact Set.infinite_range_of_injective
      (fun _ _ h => Nat.succ.inj (hq (mul_left_cancel₀ (hc i) h)))

theorem string_dense {q : F} (hq : Function.Injective (fun n : ℕ => q^n))
    {m : ℕ} (hm : 0 < m) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (y : Option (Fin 4) → F) :
    DenseAt (Set.pi Set.univ (stringSets q (q^m) c)) y := by
  apply dense_grid
  refine stringSets_infinite hq ?_ c hc
  intro i j h
  simp only [← pow_mul] at h
  exact Nat.eq_of_mul_eq_mul_left hm (hq h)

end
end BCMacdonald.Ward

/-! Vary the level last. Rational coordinates permit t, t⁻¹ and
(1-t)⁻¹ as separate inputs on the same curve. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F σ : Type*} [Field F] {s : Set F}

def CurveCoord (s : Set F) (f : F → F) : Prop :=
  ∃ a b : Polynomial F, ∀ z ∈ s, b.eval z ≠ 0 ∧ a.eval z = b.eval z * f z

theorem curve_poly (p : Polynomial F) : CurveCoord s (fun z => p.eval z) :=
  ⟨p, 1, fun _ _ => by simp⟩

theorem curve_inv (p : Polynomial F) (h : ∀ z ∈ s, p.eval z ≠ 0) :
    CurveCoord s (fun z => (p.eval z)⁻¹) :=
  ⟨1, p, fun z hz => ⟨h z hz, by rw [eval_one, mul_inv_cancel₀ (h z hz)]⟩⟩

theorem CurveCoord.add {f g : F → F} (h : CurveCoord s f) (k : CurveCoord s g) :
    CurveCoord s (fun z => f z + g z) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨a*d+c*b,b*d,fun z hz => ?_⟩
  simp only [eval_add, eval_mul, (ha z hz).2, (hc z hz).2]
  exact ⟨mul_ne_zero (ha z hz).1 (hc z hz).1, by ring⟩

theorem CurveCoord.mul {f g : F → F} (h : CurveCoord s f) (k : CurveCoord s g) :
    CurveCoord s (fun z => f z * g z) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨a*c,b*d,fun z hz => ?_⟩
  simp only [eval_mul, (ha z hz).2, (hc z hz).2]
  exact ⟨mul_ne_zero (ha z hz).1 (hc z hz).1, by ring⟩

theorem curve_eval (g : F → σ → F) (h : ∀ i, CurveCoord s (fun z => g z i))
    (p : MvPolynomial σ F) : CurveCoord s (fun z => MvPolynomial.eval (g z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, MvPolynomial.eval_C] using (curve_poly (s := s) (C a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (h i)

theorem dense_curve {S : Set (σ → F)} {x : F} (g : F → σ → F)
    (h : ∀ i, CurveCoord (insert x s) (fun z => g z i))
    (hs : s.Infinite) (ha : ∀ z ∈ s, DenseAt S (g z)) : DenseAt S (g x) := by
  intro p hp
  obtain ⟨a,b,hb⟩ := curve_eval g h p
  dsimp only at hb
  have he : a = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro z hz
    change a.eval z = Polynomial.eval z 0
    rw [(hb z (Set.mem_insert_of_mem _ hz)).2, ha z hz p hp, mul_zero, eval_zero]
  obtain ⟨hx,hz⟩ := hb x (Set.mem_insert _ _)
  rw [he, eval_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hx

end
end BCMacdonald.Ward

/-! The density step in Lemma 3. First vary all five independent
positive integer lengths, then the level along a rational curve. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F σ τ : Type*} [Field F]

theorem dense_slice {S : Set (σ ⊕ τ → F)} (u : σ → F) {A : Set (τ → F)}
    {y : τ → F} (h : DenseAt A y) (ha : ∀ z ∈ A, Sum.elim u z ∈ S) :
    DenseAt S (Sum.elim u y) := by
  intro p hp
  have hw : ∃ w : MvPolynomial τ F, ∀ z, eval z w = eval (Sum.elim u z) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a, fun z => by simp⟩
    | add f g hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      exact ⟨a+b, fun z => by rw [map_add, ha, hb, map_add]⟩
    | mul_X f i hf =>
      obtain ⟨a,ha⟩ := hf
      cases i with
      | inl i => exact ⟨a * C (u i), fun z => by simp [ha]⟩
      | inr i => exact ⟨a * X i, fun z => by simp [ha]⟩
  obtain ⟨w, hw⟩ := hw
  rw [← hw]
  exact h w fun z hz => (hw z).trans (hp _ (ha z hz))

theorem dense_strings_levels {q t : F} (hq : Function.Injective (fun n : ℕ => q^n))
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (g : F → σ → F)
    (hg : ∀ i, CurveCoord (insert t (Set.range (fun n : ℕ => q^(n+1)))) (fun z => g z i))
    {S : Set (σ ⊕ Option (Fin 4) → F)}
    (ha : ∀ n : ℕ, ∀ z ∈ Set.pi Set.univ (stringSets q (q^(n+1)) c),
      Sum.elim (g (q^(n+1))) z ∈ S) (y : Option (Fin 4) → F) :
    DenseAt S (Sum.elim (g t) y) := by
  refine dense_curve (s := Set.range (fun n : ℕ => q^(n+1)))
    (fun z => Sum.elim (g z) y) ?_ ?_ ?_
  · rintro (i|i)
    · exact hg i
    · exact ⟨Polynomial.C (y i), 1, fun _ _ => by simp⟩
  · exact Set.infinite_range_of_injective (fun _ _ h => Nat.succ.inj (hq h))
  · rintro _ ⟨n, rfl⟩
    exact dense_slice _ (string_dense hq (Nat.succ_pos n) c hc y) (ha n)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset Symmetric
noncomputable section

theorem family_dual_zero {F I : Type*} [Field F] [CharZero F]
    {S : Subalgebra F (I → F)} {p : I → ℕ → F} {v : I → F}
    (hp : ∀ k, (fun i => p i k) ∈ S) (hv : v ∈ S) (n : ℕ) :
    (fun i => Symmetric.dualRow 0 (v i) (p i) n) ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have heq : (fun i => Symmetric.dualRow 0 (v i) (p i) 0) = fun _ => (1:F) := by
        funext i
        exact Symmetric.dualRow_base 0 (v i) (p i)
      rw [heq]
      exact family_const S 1
    have hscale (k : ℕ) (hk : k < n) :
        (fun i => Shifts.scale (v i) 0 (n-k)) ∈ S := by
      have hpos : 0 < n-k := by omega
      have he : (fun i => Shifts.scale (v i) 0 (n-k)) =
          (fun i => 1-(v i)^(n-k)) := by
        funext i
        have hnz : n-k ≠ 0 := Nat.ne_of_gt hpos
        simp [Shifts.scale, zero_pow hnz]
      rw [he]
      exact S.sub_mem (family_const S 1) (S.pow_mem hv (n-k))
    have hsum : (fun i => ∑ k ∈ range n,
        Symmetric.dualRow 0 (v i) (p i) k *
          (Shifts.scale (v i) 0 (n-k) * p i (n-k-1))) ∈ S := by
      apply family_sum (range n)
      intro k hk
      have hk' : k < n := mem_range.mp hk
      exact S.mul_mem (ih k hk') (S.mul_mem (hscale k hk') (hp _))
    have heq : (fun i => Symmetric.dualRow 0 (v i) (p i) n) =
        (fun i => (n:F)⁻¹ * (∑ k ∈ range n,
          Symmetric.dualRow 0 (v i) (p i) k *
            (Shifts.scale (v i) 0 (n-k) * p i (n-k-1)))) := by
      funext i
      have h := Symmetric.dualRow_newton 0 (v i) (p i) n
      have hcast : (n:F) ≠ 0 := Nat.cast_ne_zero.mpr hn
      calc
        _ = (n:F)⁻¹ * ((n:F) * Symmetric.dualRow 0 (v i) (p i) n) := by field_simp [hcast]
        _ = _ := by rw [h]
    rw [heq]
    exact S.mul_mem (family_const S ((n:F)⁻¹)) hsum

end
end BCMacdonald.Ward

/-! Polynomial dependence along any family containing t and t⁻¹.
Use the finite split at the two ends to avoid a factor (1-t)⁻¹. -/
namespace BCMacdonald.Ward
open Finset Symmetric
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] {S : Subalgebra F (I → F)}
  {p : I → ℕ → F} {v t T : I → F}

theorem family_even_dual (hp : ∀ k, (fun i => p i k) ∈ S) (hv : v ∈ S) (n : ℕ) :
    (fun i => evenTail (v i) (dualRow 0 (v i) (fun k => p i (k+1))) n) ∈ S := by
  apply family_sum
  intro j _
  exact S.mul_mem (S.pow_mem hv j)
    (family_dual_zero (p := fun i k => p i (k+1)) (fun k => hp (k+1)) hv _)

omit [CharZero F] in
theorem family_pairCorrection (hv : v ∈ S) (n : ℕ) :
    (fun i => pairCorrection (v i) n) ∈ S := by
  unfold pairCorrection
  by_cases h : n % 2 = 0
  · simp only [if_pos h]
    exact S.pow_mem hv _
  · simp only [if_neg h]
    exact S.zero_mem

theorem family_variableMode (hp : ∀ k, (fun i => p i k) ∈ S) (ht : t ∈ S)
    (hu : (fun i => (t i)⁻¹) ∈ S) (h0 : ∀ i, t i ≠ 0) (h1 : ∀ i, t i ≠ 1)
    (hT : T ∈ S) (k : ℤ) :
    (fun i => correctedMode (p i) (t i) (T i) k) ∈ S := by
  have he (i : I) := correctedMode_parts (p i) (h0 i) (h1 i) (T i) k
  simp only [he]
  apply S.sub_mem
  · apply S.sub_mem
    · cases k with
      | ofNat n => exact family_even_dual hp ht n
      | negSucc n => exact S.zero_mem
    · cases k with
      | ofNat n => exact S.zero_mem
      | negSucc n =>
        cases n with
        | zero => exact S.zero_mem
        | succ n =>
          simp only [originMode, div_eq_mul_inv]
          exact S.neg_mem (S.mul_mem (S.mul_mem (S.pow_mem hT 2) hu) (family_even_dual hp hu n))
  · apply S.mul_mem hT
    cases k with
    | ofNat n => exact family_pairCorrection ht n
    | negSucc n =>
      cases n with
      | zero => exact S.zero_mem
      | succ n =>
        simp only [correctionMode, div_eq_mul_inv]
        exact S.mul_mem (family_pairCorrection hu n) hu

theorem family_variableMap (hp : ∀ k, (fun i => p i k) ∈ S) (ht : t ∈ S)
    (hu : (fun i => (t i)⁻¹) ∈ S) (h0 : ∀ i, t i ≠ 0) (h1 : ∀ i, t i ≠ 1)
    (hT : T ∈ S) {f : I → AddMonoidAlgebra F ℤ} (hf : FiniteModes S f) :
    (fun i => modeMap (p i) (t i) (T i) (f i)) ∈ S := by
  induction hf with
  | term k hc =>
    simp only [modeMap_lc_mul, modeMap_lp]
    exact S.mul_mem hc (family_variableMode hp ht hu h0 h1 hT k)
  | add _ _ h h' =>
    simp only [map_add]
    exact S.add_mem h h'

end
end BCMacdonald.Ward

/-! A normalized functional on an infinite basis by the strict
subdiagram recursion (9). The finite rows are genuine basis coordinates. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I M : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]

structure DeletingOperator (P : Module.Basis I F M) (D : M →ₗ[F] M)
    (wt : I → ℕ) (δ : I → F) (e : I) : Prop where
  empty : D (P e) = 0
  lower : ∀ i, D (P i) - δ i • P i ∈ Submodule.span F (P '' {j | j ≤ i ∧ wt j < wt i})
  ne : ∀ i, i ≠ e → δ i ≠ 0

namespace DeletingOperator
variable {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ}
  {δ : I → F} {e : I} (H : DeletingOperator P D wt δ e)

def rows (H : DeletingOperator P D wt δ e) : DeletionRows I F where
  empty := e
  weight := wt
  lower i := (P.repr (D (P i) - δ i • P i)).support
  lt i _ hj := (P.repr_support_subset_of_mem_span _ (H.lower i) hj).2
  diag := δ
  entry i := P.repr (D (P i) - δ i • P i)
  ne := H.ne

theorem child_le (i j : I) (hj : j ∈ H.rows.lower i) : j ≤ i :=
  (P.repr_support_subset_of_mem_span _ (H.lower i) hj).1

theorem row_eval (L : M →ₗ[F] F) (i : I) :
    L (D (P i)) = H.rows.diag i * L (P i) +
      ∑ j ∈ H.rows.lower i, H.rows.entry i j * L (P j) := by
  have he := P.constr_apply F (fun j => L (P j)) (D (P i) - δ i • P i)
  rw [P.constr_self, map_sub, map_smul] at he
  simp only [smul_eq_mul, Finsupp.sum] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem solves_iff (L : M →ₗ[F] F) :
    H.rows.Solves (fun i => L (P i)) ↔ L (P e) = 1 ∧ ∀ f, L (D f) = 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have hz : L.comp D = 0 := by
      apply P.ext
      intro i
      change L (D (P i)) = 0
      by_cases hi : i = e
      · rw [hi, H.empty, map_zero]
      rw [H.row_eval]
      exact h.2 i hi
    exact fun f => DFunLike.congr_fun hz f
  · rintro ⟨h, hg⟩
    refine ⟨h, fun i _ => ?_⟩
    rw [← H.row_eval, hg]

def functional (H : DeletingOperator P D wt δ e) : M →ₗ[F] F := P.constr F H.rows.moment

theorem functional_apply (i : I) : H.functional (P i) = H.rows.moment i :=
  P.constr_basis F _ _

theorem functional_spec : H.functional (P e) = 1 ∧ ∀ f, H.functional (D f) = 0 := by
  rw [← H.solves_iff]
  simp only [H.functional_apply]
  exact H.rows.moment_solves

include H in
theorem existsUnique_functional :
    ∃! L : M →ₗ[F] F, L (P e) = 1 ∧ ∀ f, L (D f) = 0 := by
  refine ⟨H.functional, H.functional_spec, fun L h => P.ext fun i => ?_⟩
  rw [H.functional_apply]
  exact congrFun (H.rows.moment_unique ((H.solves_iff L).mpr h)) i

end DeletingOperator
end
end BCMacdonald.Ward

/-! Transfer one additional row from samples to the operator solution.
All triangularity is at the target. At the samples it suffices to
annihilate the finite list of tests in the chosen weight bound. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I M σ : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]
  {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ}
  {δ : I → F} {e : I}

theorem DeletingOperator.local_compare (H : DeletingOperator P D wt δ e)
    (s : Finset I) (hc : ∀ i ∈ s, H.rows.lower i ⊆ s)
    (L : M →ₗ[F] F) (hL : ∀ i ∈ s, i ≠ e → L (D (P i)) = 0)
    (i : I) (hi : i ∈ s) :
    L (P i) = L (P e) * H.functional (P i) := by
  induction hw : wt i using Nat.strong_induction_on generalizing i with
  | h w ih =>
    by_cases he : i = e
    · rw [he, H.functional_spec.1, mul_one]
    have h := hL i hi he
    rw [H.row_eval] at h
    have hg := H.functional_spec.2 (P i)
    rw [H.row_eval] at hg
    have hs : (∑ j ∈ H.rows.lower i, H.rows.entry i j * L (P j)) =
        L (P e) * ∑ j ∈ H.rows.lower i, H.rows.entry i j * H.functional (P j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjw : wt j < wt i := H.rows.lt i j hj
      rw [ih _ (hjw.trans_eq hw) j (hc i hi hj) rfl]
      ring
    rw [hs] at h
    apply mul_left_cancel₀ (H.rows.ne i he)
    linear_combination h - L (P e) * hg

theorem DeletingOperator.local_vanish (H : DeletingOperator P D wt δ e)
    (s : Finset I) (hc : ∀ i ∈ s, H.rows.lower i ⊆ s)
    (L : M →ₗ[F] F) (hL : ∀ i ∈ s, i ≠ e → L (D (P i)) = 0)
    (hne : ∃ i ∈ s, L (P i) ≠ 0) (f : M) (hf : (P.repr f).support ⊆ s)
    (hz : L f = 0) : H.functional f = 0 := by
  have he := H.local_compare s hc L hL
  obtain ⟨i, hi, hne⟩ := hne
  have hn : L (P e) ≠ 0 := by
    intro h
    exact hne (by rw [he i hi, h, zero_mul])
  apply (mul_eq_zero.mp (show L (P e) * H.functional f = 0 from ?_)).resolve_left hn
  rw [← hz, ← eval_basis_on P s L hf, ← eval_basis_on P s H.functional hf, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he j j.property]
  ring

end
end BCMacdonald.Ward

/-! A finite square test matrix with the empty column of the operator
replaced by the additional Ward test, written as rows. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I M σ : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]
  {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ}
  {δ : I → F} {e : I}

theorem DeletingOperator.transfer (H : DeletingOperator P D wt δ e)
    {S : Set (σ → F)} {y : σ → F} (h : DenseAt S y)
    (s : Finset I) (he : e ∈ s) (hc : ∀ i ∈ s, H.rows.lower i ⊆ s)
    (U : I → (σ → F) → M) (R : (σ → F) → M)
    (hp : ∀ i ∈ s, PolyComb (U i)) (hr : PolyComb R)
    (hs : ∀ i ∈ s, ∀ x, (P.repr (U i x)).support ⊆ s)
    (ht : ∀ x, (P.repr (R x)).support ⊆ s)
    (hy : ∀ i ∈ s, U i y = D (P i))
    (ha : ∀ x ∈ S, ∃ L : M →ₗ[F] F, L (P e) ≠ 0 ∧ L (R x) = 0 ∧
        ∀ i ∈ s, L (U i x) = 0) :
    H.functional (R y) = 0 := by
  classical
  let Z : s → (σ → F) → M := fun i => if i.val = e then R else U i.val
  have hz (i : s) : PolyComb (Z i) := by
    unfold Z
    split
    · exact hr
    · exact hp i i.property
  have hb (i : s) (x) : (P.repr (Z i x)).support ⊆ s := by
    unfold Z
    split
    · exact ht x
    · exact hs i i.property x
  obtain ⟨L, hn, hl⟩ := h.kernel P s Z hz hb (by
    intro x hx
    obtain ⟨J, hJ, hR, hU⟩ := ha x hx
    refine ⟨J, ⟨e, he, hJ⟩, fun i => ?_⟩
    unfold Z
    split
    · exact hR
    · exact hU i i.property)
  refine H.local_vanish s hc L ?_ hn (R y) (ht y) ?_
  · intro i hi hne
    simpa only [Z, if_neg hne, hy i hi] using hl ⟨i,hi⟩
  · simpa only [Z, if_pos rfl] using hl ⟨e,he⟩

end
end BCMacdonald.Ward

/-! A weight filtration supplies the finite square matrix for any
additional polynomial row. A degree estimate for the row is unnecessary. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I M σ : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]
  {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ}
  {δ : I → F} {e : I}

theorem DeletingOperator.transfer_filtered (H : DeletingOperator P D wt δ e)
    {S : Set (σ → F)} {y : σ → F} (h : DenseAt S y)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (U : I → (σ → F) → M) (R : (σ → F) → M)
    (hp : ∀ i, PolyComb (U i)) (hr : PolyComb R)
    (hs : ∀ i x, ∀ j ∈ (P.repr (U i x)).support, wt j ≤ wt i)
    (hy : ∀ i, U i y = D (P i))
    (ha : ∀ x ∈ S, ∃ L : M →ₗ[F] F, L (P e) ≠ 0 ∧ L (R x) = 0 ∧ ∀ i, L (U i x) = 0) :
    H.functional (R y) = 0 := by
  classical
  obtain ⟨r, hr'⟩ := hr.uniform_support P
  let n := max (wt e) (r.sup wt)
  let s := (hw n).toFinset
  have hm (i : I) : i ∈ s ↔ wt i ≤ n := (hw n).mem_toFinset
  refine H.transfer h s ((hm e).mpr (le_max_left _ _)) ?_ U R (fun i _ => hp i)
    hr ?_ ?_ (fun i _ => hy i) ?_
  · intro i hi j hj
    have hg : wt j < wt i := H.rows.lt i j hj
    exact (hm j).mpr (hg.le.trans ((hm i).mp hi))
  · intro i hi x j hj
    exact (hm j).mpr ((hs i x j hj).trans ((hm i).mp hi))
  · intro x j hj
    exact (hm j).mpr ((le_sup (f := wt) (hr' x hj)).trans (le_max_right _ _))
  · intro x hx
    obtain ⟨L, hl, hz, hu⟩ := ha x hx
    exact ⟨L, hl, hz, fun i _ => hu i⟩

end
end BCMacdonald.Ward

/-! Only the samples and the target lie on the parameter curve.
Truncating each polynomial lift keeps a uniform filtration everywhere. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I M σ : Type*} [Field F] [AddCommGroup M] [Module F M]

def truncateWeight (P : Module.Basis I F M) (wt : I → ℕ) (n : ℕ) : M →ₗ[F] M :=
  P.constr F (fun i => if wt i ≤ n then P i else 0)

theorem truncateWeight_image (P : Module.Basis I F M) (wt : I → ℕ) (n : ℕ) (f : M) :
    ∀ j ∈ (P.repr (truncateWeight P wt n f)).support, wt j ≤ n := by
  suffices truncateWeight P wt n f ∈ Submodule.span F (P '' {i | wt i ≤ n}) from
    fun _ hj => P.repr_support_subset_of_mem_span _ this hj
  rw [truncateWeight, P.constr_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  split
  next h => exact Submodule.subset_span ⟨i, h, rfl⟩
  next => exact Submodule.zero_mem _

theorem truncateWeight_eq (P : Module.Basis I F M) (wt : I → ℕ) (n : ℕ) (f : M)
    (hf : ∀ j ∈ (P.repr f).support, wt j ≤ n) : truncateWeight P wt n f = f := by
  rw [truncateWeight, P.constr_apply, Finsupp.sum]
  conv => rhs; rw [← P.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  exact sum_congr rfl fun i hi => by rw [if_pos (hf i hi)]

def PolyOn (A : Set (σ → F)) (f : (σ → F) → M) : Prop :=
  ∃ g, PolyComb g ∧ ∀ x ∈ A, g x = f x

variable [Preorder I] {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ}
    {δ : I → F} {e : I}

theorem DeletingOperator.transfer_on (H : DeletingOperator P D wt δ e)
    {A S : Set (σ → F)} {y : σ → F} (h : DenseAt S y) (hy : y ∈ A) (hs : S ⊆ A)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (U : I → (σ → F) → M) (R : (σ → F) → M)
    (hp : ∀ i, PolyOn A (U i)) (hr : PolyOn A R)
    (hm : ∀ i x, x ∈ A → ∀ j ∈ (P.repr (U i x)).support, wt j ≤ wt i)
    (hd : ∀ i, U i y = D (P i))
    (ha : ∀ x ∈ S, ∃ L : M →ₗ[F] F, L (P e) ≠ 0 ∧ L (R x) = 0 ∧ ∀ i, L (U i x) = 0) :
    H.functional (R y) = 0 := by
  unfold PolyOn at hp
  choose V hv he using hp
  obtain ⟨B,hb,hb'⟩ := hr
  let W := fun i x => truncateWeight P wt (wt i) (V i x)
  have he' (i : I) (x) (hx : x ∈ A) : W i x = U i x := by
    unfold W
    rw [he i x hx, truncateWeight_eq P wt _ _ (hm i x hx)]
  rw [← hb' y hy]
  refine H.transfer_filtered h hw W B (fun i => (hv i).map _) hb
    (fun i x => truncateWeight_image P wt _ _) (fun i => (he' i y hy).trans (hd i)) ?_
  intro x hx
  obtain ⟨L, hl, hr, hu⟩ := ha x hx
  exact ⟨L, hl, by rw [hb' x (hs hx), hr], fun i => by rw [he' i x (hs hx), hu]⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open PowerSeries
noncomputable section

variable {F : Type*} [Field F]

def zcoeff (A : PowerSeries F) (k : ℤ) := if 0 ≤ k then coeff k.toNat A else 0

def side (rev : Bool) (k : ℤ) := if rev then -k else k

def pairing (rev : Bool) (A : PowerSeries F) (d : ℤ) : AddMonoidAlgebra F ℤ →+ F where
  toFun h := extractMode h (fun k => zcoeff A (side rev k + d))
  map_zero' := by simp [extractMode]
  map_add' _ _ := Finsupp.sum_add_index (fun _ _ => zero_mul _)
    (fun _ _ _ _ => add_mul _ _ _)

theorem zcoeff_nat (A : PowerSeries F) (n : ℕ) : zcoeff A n = coeff n A := by
  simp [zcoeff]

theorem zcoeff_sub (A B : PowerSeries F) (k : ℤ) :
    zcoeff (A-B) k = zcoeff A k - zcoeff B k := by
  unfold zcoeff
  split <;> simp

theorem zcoeff_const (c : F) (A : PowerSeries F) (k : ℤ) :
    zcoeff (C c * A) k = c * zcoeff A k := by
  unfold zcoeff
  split <;> simp [coeff_C_mul]

theorem zcoeff_pow (n : ℕ) (A : PowerSeries F) (k : ℤ) :
    zcoeff (X^n * A) k = zcoeff A (k-n) := by
  unfold zcoeff
  rw [coeff_X_pow_mul', show k.toNat - n = (k - (n:ℤ)).toNat by omega]
  split_ifs <;> first | rfl | omega

theorem pairing_single (rev : Bool) (A : PowerSeries F) (d k : ℤ) (c : F) :
    pairing rev A d (AddMonoidAlgebra.single k c) = c * zcoeff A (side rev k+d) := by
  change (Finsupp.single k c).sum (fun j v => v * zcoeff A (side rev j+d)) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem pairing_lc (rev : Bool) (A : PowerSeries F) (d : ℤ) (c : F) :
    pairing rev A d (lc c) = c * zcoeff A d := by
  change pairing rev A d (AddMonoidAlgebra.single 0 c) = _
  simp [pairing_single, side]

theorem pairing_down (rev : Bool) (A : PowerSeries F) (d : ℤ) (a : F) (n : ℕ)
    (h : AddMonoidAlgebra F ℤ) :
    pairing rev A d ((1-lc a * lp (-1)^n) * h) =
    pairing rev (if rev then (X^n-C a)*A else (1-C a*X^n)*A)
      (if rev then d+n else d) h := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h g ih ig => rw [mul_add, map_add, ih, ig, map_add]
  | single k c =>
    change pairing rev A d ((1-lc a * lp (-1)^n) * AddMonoidAlgebra.single k c) =
      pairing rev _ _ (AddMonoidAlgebra.single k c)
    rw [sub_mul, one_mul, lp_pow, lc_mul_lp, AddMonoidAlgebra.single_mul_single,
      map_sub, pairing_single, pairing_single, pairing_single]
    cases rev <;> simp only [side, Bool.false_eq_true, if_false, if_true, sub_mul, one_mul,
      mul_assoc, zcoeff_sub, zcoeff_pow, zcoeff_const]
    · rw [show (n:ℤ)* -1+k+d = k+d-n by omega]
      ring
    · rw [show -((n:ℤ)* -1+k)+d = -k+(d+n) by omega,
        show -k+(d+n)-n = -k+d by omega]
      ring

end
end BCMacdonald.Ward

/-! Move the four boundary factors from the Laurent numerator into
the extracting series. At zero each factor shifts the offset by one. -/
namespace BCMacdonald.Ward
open PowerSeries
noncomputable section

variable {F : Type*} [Field F]

def frontNumer (a b c d : F) : PowerSeries F :=
  (1-C a*X)*(1-C b*X)*(1-C c*X)*(1-C d*X)

def backNumer (a b c d : F) : PowerSeries F :=
  (X-C a)*(X-C b)*(X-C c)*(X-C d)

theorem pairing_front_step (A : PowerSeries F) (a : F) (h : AddMonoidAlgebra F ℤ) :
    pairing false A 0 ((1-lc a*lp (-1))*h) = pairing false ((1-C a*X)*A) 0 h := by
  simpa using pairing_down false A 0 a 1 h

theorem pairing_back_step (A : PowerSeries F) (k : ℤ) (a : F) (h : AddMonoidAlgebra F ℤ) :
    pairing true A k ((1-lc a*lp (-1))*h) = pairing true ((X-C a)*A) (k+1) h := by
  simpa using pairing_down true A k a 1 h

theorem pairing_front (A : PowerSeries F) (a b c d : F) (h : AddMonoidAlgebra F ℤ) :
    pairing false A 0 (fourNumerL a b c d * h) =
      pairing false (frontNumer a b c d * A) 0 h := by
  simp only [fourNumerL, mul_assoc, pairing_front_step, frontNumer]
  congr 2
  ring

theorem pairing_back (A : PowerSeries F) (a b c d : F) (h : AddMonoidAlgebra F ℤ) :
    pairing true A (-4) (fourNumerL a b c d * h) =
      pairing true (backNumer a b c d * A) 0 h := by
  simp only [fourNumerL, mul_assoc, pairing_back_step, backNumer]
  congr 2
  ring

theorem pairing_pole_front (A : PowerSeries F) (q : F) (h : AddMonoidAlgebra F ℤ) :
    pairing false A 0 (poleFactor q * h) = pairing false ((1-C q*X^2)*A) 0 h := by
  simpa [poleFactor] using pairing_down false A 0 q 2 h

theorem pairing_pole_back (A : PowerSeries F) (q : F) (h : AddMonoidAlgebra F ℤ) :
    pairing true A (-4) (poleFactor q * h) = pairing true ((X^2-C q)*A) (-2) h := by
  exact pairing_down true A (-4) q 2 h

end
end BCMacdonald.Ward
