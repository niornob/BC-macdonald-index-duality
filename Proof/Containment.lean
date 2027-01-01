import Mathlib.Data.Nat.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Proof.Vertex

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

theorem eigen_row_sum {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F) (i r : ℕ) :
    (1-t)*t^i*((q⁻¹)^r-1) - (t*Ω/q)*(1-t⁻¹)*(t⁻¹)^i*(q^r-1) =
      ((1-t)*(1-q)/q)*∑ j ∈ Finset.range r,
        ((q^j*(t⁻¹)^i)⁻¹ - Ω*(q^j*(t⁻¹)^i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ← ih, pow_succ, pow_succ]
    simp only [mul_inv, inv_pow, inv_inv]
    field_simp
    ring

theorem eigen_box_sum {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F)
    (n : ℕ) (lam : ℕ → ℕ) :
    (1-t)*(∑ i ∈ range n, t^i*((q⁻¹)^(lam i)-1)) -
      (t*Ω/q)*(1-t⁻¹)*(∑ i ∈ range n, (t⁻¹)^i*(q^(lam i)-1)) =
      ((1-t)*(1-q)/q) * ∑ i ∈ range n, ∑ j ∈ range (lam i),
        ((q^j*(t⁻¹)^i)⁻¹ - Ω*(q^j*(t⁻¹)^i)) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc (t*Ω/q*(1-t⁻¹))]
  exact eigen_row_sum hq ht Ω i (lam i)

end
end BCMacdonald.Ward

/-! Reduction of the zero-mode spectrum to the ordinary type A first
difference equation. The latter remains an input, stated explicitly. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [DecidableEq ι]

def firstWeight (s : Finset ι) (a : ι → F) (t : F) (i : ι) :=
  ∏ j ∈ s.erase i, ((t*a i - a j)/(a i - a j))

theorem firstWeight_rescale (s : Finset ι) (a : ι → F) {v : F} (hv : v ≠ 0)
    {i : ι} (hi : i ∈ s) :
    weight s a v i = v^(s.card-1) * firstWeight s a v⁻¹ i := by
  rw [weight, firstWeight, ← card_erase_of_mem hi, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← mul_div_assoc, mul_sub, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]

def ordinaryEigen (u t : F) (lam : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, t^(n-1-i) * u^(lam i)

def vertexEigen (u v : F) (lam : ℕ → ℕ) (n : ℕ) :=
  1 + (1-v) * ∑ i ∈ range n, v^i * (u^(lam i)-1)

theorem vertexEigen_scale (u : F) {v : F} (hv : v ≠ 0) (lam : ℕ → ℕ) (n : ℕ) :
    v^n + (1-v) * (v^(n-1) * ordinaryEigen u v⁻¹ lam n) = vertexEigen u v lam n := by
  have he : v^(n-1) * ordinaryEigen u v⁻¹ lam n =
      ∑ i ∈ range n, v^i * u^(lam i) := by
    rw [ordinaryEigen, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have e : v^(n-1) = v^i * v^(n-1-i) := by rw [← pow_add, show i+(n-1-i)=n-1 by omega]
    rw [e, ← mul_assoc, mul_assoc (v^i), ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
  rw [he, vertexEigen]
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib]
  have hg := geom_sum_mul v n
  linear_combination -hg

theorem vertexEigen_stable (u v : F) (lam : ℕ → ℕ) {N n : ℕ}
    (h : ∀ i ≥ N, lam i = 0) (hn : N ≤ n) :
    vertexEigen u v lam n = vertexEigen u v lam N := by
  have he : (∑ i ∈ range N, v^i * (u^(lam i)-1)) =
      ∑ i ∈ range n, v^i * (u^(lam i)-1) := by
    refine sum_subset (range_mono hn) fun i _ hi => ?_
    simp [h i (by simpa using hi)]
  rw [vertexEigen, vertexEigen, he]

/-- The eigenvalue equation at a finite alphabet of ordinary letters. -/
def FirstDifferenceAt (s : Finset ι) (a : ι → F) (u t : F) (lam : ℕ → ℕ)
    (f : MvPolynomial ℕ F) : Prop :=
  (∑ i ∈ s, firstWeight s a t i *
    eval (ordinaryPowers s (Function.update a i (u*a i))) f) =
    ordinaryEigen u t lam s.card * eval (ordinaryPowers s a) f

variable [CharZero F]

theorem vertexEigen_at (s : Finset ι) (a : ι → F) (hi : Set.InjOn a s)
    (ha : ∀ i ∈ s, a i ≠ 0) {u v : F} (hv : v ≠ 0) (h1 : v ≠ 1)
    {lam : ℕ → ℕ} {f : MvPolynomial ℕ F} (h : FirstDifferenceAt s a u v⁻¹ lam f) :
    eval (ordinaryPowers s a) (vertexMode u v 0 f) =
      vertexEigen u v lam s.card * eval (ordinaryPowers s a) f := by
  rw [vertexMode_zero_finite s a hi ha u h1, ← vertexEigen_scale u hv,
    add_mul, mul_assoc (1-v), mul_assoc (v^(s.card-1)), ← h, mul_sum (s := s) (a := v^(s.card-1))]
  congr 2
  refine sum_congr rfl fun i hmem => ?_
  rw [firstWeight_rescale s a hv hmem, mul_assoc]

theorem vertex_zero_of_first [DecidableEq F] {u v : F} (hv : v ≠ 0) (h1 : v ≠ 1)
    {lam : ℕ → ℕ} {N : ℕ} (hlam : ∀ i ≥ N, lam i = 0)
    {f : MvPolynomial ℕ F}
    (h : ∀ s : Finset F, N ≤ s.card → (∀ z ∈ s, z ≠ 0) →
      FirstDifferenceAt s id u v⁻¹ lam f) :
    vertexMode u v 0 f = vertexEigen u v lam N • f := by
  apply ordinary_ext N
  intro s hs hn
  rw [vertexEigen_at s id Function.injective_id.injOn hn hv h1 (h s hs hn),
    vertexEigen_stable u v lam hlam hs, smul_eq_C_mul, map_mul, eval_C]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F]

def addLetterPoly (x : ℕ → F) : MvPolynomial ℕ F →+* Polynomial F :=
  eval₂Hom Polynomial.C (fun k => Polynomial.C (x k) + Polynomial.X^(k+1))

theorem eval_addLetterPoly (x : ℕ → F) (z : F) (f : MvPolynomial ℕ F) :
    (addLetterPoly x f).eval z = eval (x + Alphabet.letter z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [addLetterPoly, eval₂Hom_C, Polynomial.eval_C, eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, eval_X, addLetterPoly, eval₂Hom_X',
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rfl

theorem addLetterPoly_zero (x : ℕ → F) (f : MvPolynomial ℕ F) :
    (addLetterPoly x f).coeff 0 = eval x f := by
  have h := eval_addLetterPoly x 0 f
  have e : Alphabet.letter (0:F) = 0 := by
    funext j
    simp [Alphabet.letter]
  rw [e, add_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h
  exact h

theorem addLetterPoly_linear (x : ℕ → F) (f : MvPolynomial ℕ F) :
    (addLetterPoly x f).coeff 1 = eval x (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [addLetterPoly, eval₂Hom_C]
  | add f g hf hg =>
    rw [map_add, Polynomial.coeff_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    have e : addLetterPoly x (X i) = Polynomial.C (x i) + Polynomial.X^(i+1) := by
      rw [addLetterPoly, eval₂Hom_X']
    rw [map_mul, e, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X_pow', hf, pderiv_mul, map_add, map_mul, map_mul, eval_X]
    cases i with
    | zero => simp [addLetterPoly_zero]
    | succ i => simp [pderiv_X_of_ne (Nat.succ_ne_zero i)]

def HasWeight (f : MvPolynomial ℕ F) (d : ℕ) : Prop :=
  ∀ (x : ℕ → F) (a : F), eval (fun k => a^(k+1)*x k) f = a^d * eval x f

variable [Preorder I]

def BranchAtOne (P : I → MvPolynomial ℕ F) (wt : I → ℕ) : Prop :=
  ∀ i, ∃ (s : Finset I) (c : I → F), (∀ j ∈ s, j ≤ i ∧ wt j ≤ wt i) ∧
    ∀ x : ℕ → F, eval (x + Alphabet.letter 1) (P i) = ∑ j ∈ s, c j * eval x (P j)

end
end BCMacdonald.Ward

/-! A homogeneous branch at 1 gives the polynomial branch at z.
Reading its linear coefficient gives the one-box input to the commutator. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [Preorder I] [Infinite F]
variable {P : I → MvPolynomial ℕ F} {wt : I → ℕ}

theorem branch_polynomial (hw : ∀ i, HasWeight (P i) (wt i)) (i : I)
    (s : Finset I) (c : I → F) (hs : ∀ j ∈ s, j ≤ i ∧ wt j ≤ wt i)
    (he : ∀ x : ℕ → F, eval (x + Alphabet.letter 1) (P i) = ∑ j ∈ s, c j * eval x (P j))
    (x : ℕ → F) :
    addLetterPoly x (P i) =
      ∑ j ∈ s, Polynomial.C (c j * eval x (P j)) * Polynomial.X^(wt i-wt j) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:F)).infinite_compl.mono
  intro z hz
  have hz' : z ≠ 0 := hz
  let y := fun k : ℕ => x k / z^(k+1)
  have hy : (fun k => z^(k+1)*y k) = x := by
    funext k
    exact mul_div_cancel₀ _ (pow_ne_zero _ hz')
  have hy' : (fun k => z^(k+1)*(y + Alphabet.letter (1:F)) k) = x + Alphabet.letter z := by
    funext k
    simp only [Pi.add_apply, mul_add, Alphabet.letter, one_pow, mul_one]
    rw [show z^(k+1) * y k = x k from congrFun hy k]
  have hw' (j : I) := hw j y z
  simp only [Set.mem_setOf, eval_addLetterPoly, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hy', hw i, he y, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := hw' j
  rw [hy] at h
  rw [h, show z^(wt i) = z^(wt j)*z^(wt i-wt j) by
    rw [← pow_add, Nat.add_sub_of_le (hs j hj).2]]
  ring

theorem BranchAtOne.deriv (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) : pderiv 0 (P i) ∈ boxSlice F P wt i 1 := by
  classical
  obtain ⟨s,c,hs,he⟩ := h i
  have hd : pderiv 0 (P i) =
      ∑ j ∈ s, if 1 = wt i - wt j then c j • P j else 0 := by
    apply MvPolynomial.funext
    intro x
    rw [← addLetterPoly_linear, branch_polynomial hw i s c hs he, Polynomial.finset_sum_coeff,
      map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split <;> simp [smul_eq_C_mul]
  rw [hd]
  apply Submodule.sum_mem
  intro j hj
  split
  next hji =>
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j, ⟨(hs j hj).1, by omega⟩, rfl⟩
  next => exact Submodule.zero_mem _

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [Infinite F] [Preorder I]
variable {P : I → MvPolynomial ℕ F} {wt : I → ℕ}

theorem shift_poly_ext {f g : Polynomial (MvPolynomial ℕ F)}
    (h : ∀ (x : ℕ → F) (z : F), Polynomial.eval₂ (eval x) z f =
      Polynomial.eval₂ (eval x) z g) : f = g := by
  ext n : 1
  apply MvPolynomial.funext
  intro x
  have he : f.map (eval x) = g.map (eval x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro z _
    rw [Set.mem_setOf, Polynomial.eval_map, Polynomial.eval_map, h]
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, he]

omit [Infinite F] in
theorem replaceLetter_add (x : ℕ → F) (z u : F) :
    replaceLetter x z u = replaceLetter x z 0 + Alphabet.letter (u*z) := by
  funext k
  simp only [replaceLetter, Pi.add_apply, Alphabet.letter, mul_pow, zero_pow (Nat.succ_ne_zero k)]
  ring

omit [Infinite F] in
theorem replaceLetter_back (x : ℕ → F) (z : F) :
    replaceLetter x z 0 + Alphabet.letter z = x := by
  funext k
  simp only [replaceLetter, Pi.add_apply, Alphabet.letter, zero_pow (Nat.succ_ne_zero k)]
  ring

theorem BranchAtOne.shift_rec (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) (u : F) :
    ∃ (s : Finset I) (b : I → F), (∀ j ∈ s, j ≤ i ∧ wt j < wt i) ∧
      vertexShift u (P i) = Polynomial.C (P i) +
        ∑ j ∈ s, Polynomial.C (C (b j)) * vertexShift 0 (P j) *
          Polynomial.X^(wt i-wt j) := by
  classical
  obtain ⟨s,c,hs,he⟩ := h i
  refine ⟨s.filter (fun j => wt j < wt i), fun j => c j * (u^(wt i-wt j)-1), ?_, ?_⟩
  · intro j hj
    exact ⟨(hs j (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  apply shift_poly_ext
  intro x z
  let y := replaceLetter x z 0
  have H (a : F) : eval (y + Alphabet.letter a) (P i) =
      ∑ j ∈ s, c j * eval y (P j) * a^(wt i-wt j) := by
    rw [← eval_addLetterPoly, branch_polynomial hw i s c hs he, Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [eval_vertexShift, replaceLetter_add, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_finset_sum, add_comm (eval x (P i)), ← sub_eq_iff_eq_add, H (u*z)]
  have Hz := H z
  rw [show y + Alphabet.letter z = x from replaceLetter_back x z] at Hz
  rw [Hz, ← sum_sub_distrib]
  calc
    _ = ∑ j ∈ s, c j * (u^(wt i-wt j)-1) * eval y (P j) * z^(wt i-wt j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    _ = _ := by
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, eval_C,
        eval_vertexShift, Polynomial.eval₂_X_pow]
      symm
      refine sum_subset (filter_subset _ _) fun j hj hn => ?_
      have heq : wt i - wt j = 0 := by
        have hle : ¬wt j < wt i := by simpa [hj] using hn
        omega
      rw [heq, pow_zero, sub_self, mul_zero, zero_mul, zero_mul]

theorem BranchAtOne.shift_slice (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) (u : F) (k : ℕ) :
    (vertexShift u (P i)).coeff k ∈ boxSlice F P wt i k := by
  induction e : wt i using Nat.strong_induction_on generalizing i u k with
  | h w ih =>
    by_cases hk : k = 0
    · rw [hk, vertexShift_coeff_zero]
      exact boxSlice_self F P wt i
    obtain ⟨s,b,hs,he⟩ := h.shift_rec hw i u
    rw [he, Polynomial.coeff_add, Polynomial.coeff_C, if_neg hk, zero_add,
      Polynomial.finset_sum_coeff]
    apply Submodule.sum_mem
    intro j hj
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
    split
    next ht =>
      rw [← smul_eq_C_mul]
      apply Submodule.smul_mem
      have hji := hs j hj
      have hlt : wt j < w := hji.2.trans_eq e
      have hsub := ih (wt j) hlt j 0 (k-(wt i-wt j)) rfl
      have H := boxSlice_trans hji.1 (show wt j + (wt i-wt j) = wt i by omega) hsub
      rw [Nat.add_sub_of_le ht] at H
      exact H
    next => exact Submodule.zero_mem _

end
end BCMacdonald.Ward

/-! Conditional input boundary of Lemma 2. One-letter branching and
the finite first difference equation suffice for the vertex terms. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [Preorder I]

structure VertexData [DecidableEq F] (P : I → MvPolynomial ℕ F) (wt : I → ℕ)
    (lam : I → ℕ → ℕ) (cut : I → ℕ) (u v : F) : Prop where
  homogeneous : ∀ i, HasWeight (P i) (wt i)
  branch : BranchAtOne P wt
  tail : ∀ i j, cut i ≤ j → lam i j = 0
  finite : ∀ i (s : Finset F), cut i ≤ s.card → (∀ z ∈ s, z ≠ 0) →
    FirstDifferenceAt s id u v⁻¹ (lam i) (P i)

variable {P : I → MvPolynomial ℕ F} {wt : I → ℕ} {lam : I → ℕ → ℕ}
    {cut : I → ℕ} {u v : F} [DecidableEq F] [CharZero F]

theorem VertexData.diagonal (h : VertexData P wt lam cut u v) (hv : v ≠ 0)
    (h1 : v ≠ 1) (i : I) :
    vertexMode u v 0 (P i) = vertexEigen u v (lam i) (cut i) • P i :=
  vertex_zero_of_first hv h1 (h.tail i) (h.finite i)

theorem VertexData.deletes (h : VertexData P wt lam cut u v) (hv : v ≠ 0)
    (h1 : v ≠ 1) (k : ℕ) : Deletes P wt k (vertexLinear u v k) :=
  vertex_deletes P wt u v h1 _ (h.diagonal hv h1) (h.branch.deriv h.homogeneous) k

theorem VertexData.shifted_slice (h : VertexData P wt lam cut u v) (hv : v ≠ 0)
    (h1 : v ≠ 1) (i : I) (w : F) (a b : ℕ) :
    vertexMode u v (a+b) ((vertexShift w (P i)).coeff b) ∈ boxSlice F P wt i (a+2*b) := by
  rw [show a+2*b = b+(a+b) by omega]
  exact (h.deletes hv h1 (a+b)).map_slice i (h.branch.shift_slice h.homogeneous i w b)

def strictBoxes (F : Type*) [Field F] (P : I → MvPolynomial ℕ F) (wt : I → ℕ) (i : I) :=
  Submodule.span F (P '' {j | j ≤ i ∧ wt j < wt i})

omit [CharZero F] [DecidableEq F] in
theorem boxSlice_strict (P : I → MvPolynomial ℕ F) (wt : I → ℕ) (i : I)
    {k : ℕ} (hk : 0 < k) : boxSlice F P wt i k ≤ strictBoxes F P wt i := by
  apply Submodule.span_mono
  rintro _ ⟨j, ⟨hji, hw⟩, rfl⟩
  exact ⟨j, ⟨hji, by omega⟩, rfl⟩

theorem VertexData.shifted_strict (h : VertexData P wt lam cut u v) (hv : v ≠ 0)
    (h1 : v ≠ 1) (i : I) (w : F) {a b : ℕ} (hab : 0 < a+b) :
    vertexMode u v (a+b) ((vertexShift w (P i)).coeff b) ∈ strictBoxes F P wt i :=
  boxSlice_strict P wt i (show 0 < a+2*b by omega) (h.shifted_slice hv h1 i w a b)

def vertexBlock (u v w : F) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (f : MvPolynomial ℕ F) :=
  ∑ r ∈ s, c r • vertexMode u v (r.1+r.2) ((vertexShift w f).coeff r.2)

theorem VertexData.block_lower (h : VertexData P wt lam cut u v) (hv : v ≠ 0)
    (h1 : v ≠ 1) (i : I) (w : F) (s : Finset (ℕ × ℕ)) (hs : (0,0) ∈ s)
    (c : ℕ × ℕ → F) :
    vertexBlock u v w s c (P i) -
      (c (0,0) * vertexEigen u v (lam i) (cut i)) • P i ∈ strictBoxes F P wt i := by
  rw [vertexBlock, ← add_sum_erase _ _ hs]
  simp only [zero_add, vertexShift_coeff_zero, h.diagonal hv h1, smul_smul, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro r hr
  apply Submodule.smul_mem
  apply h.shifted_strict hv h1
  have hn := (mem_erase.mp hr).1
  rcases r with ⟨a,b⟩
  simp only [ne_eq, Prod.mk.injEq] at hn
  dsimp
  omega

omit [CharZero F] [DecidableEq F] in
theorem vertexEigen_box {q t : F} (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F)
    (n : ℕ) (d : ℕ → ℕ) :
    (vertexEigen q⁻¹ t d n - 1) - (t*Ω/q)*(vertexEigen q t⁻¹ d n - 1) =
      ((1-t)*(1-q)/q) * ∑ i ∈ range n, ∑ j ∈ range (d i),
        ((q^j*(t⁻¹)^i)⁻¹ - Ω*(q^j*(t⁻¹)^i)) := by
  rw [vertexEigen, vertexEigen, add_sub_cancel_left, add_sub_cancel_left,
    ← mul_assoc, eigen_box_sum hq ht]

end
end BCMacdonald.Ward

/-! The two translations in (4) preserve strict lower spans.
The residue numerator has no diagonal contribution. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [Preorder I]

def shiftAt (u z : F) : Module.End F (MvPolynomial ℕ F) where
  toFun f := (vertexShift u f).eval (C z)
  map_add' f g := by rw [map_add, Polynomial.eval_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, map_mul, vertexShift_C,
      Polynomial.eval_mul, Polynomial.eval_C]

theorem eval_shiftAt (u z : F) (x : ℕ → F) (f : MvPolynomial ℕ F) :
    eval x (shiftAt u z f) = eval (replaceLetter x z u) f := by
  change eval x ((vertexShift u f).eval (C z)) = _
  rw [← eval_vertexShift, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
    map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul, map_pow, eval_C]

theorem eval_difference (q z : F) (hz : z ≠ 0) (x : ℕ → F) (f : MvPolynomial ℕ F) :
    laurentHom z hz (shiftDiff q (powerInput x) f) =
      eval x (shiftAt q⁻¹ z (shiftAt q z⁻¹ f) - f) := by
  rw [shiftDiff, map_sub, laurentHom_lc, map_sub, eval_shiftAt, eval_shiftAt]
  congr 1
  induction f using MvPolynomial.induction_on with
  | C a => rw [shifted, eval₂Hom_C, laurentHom_lc, eval_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, eval_X, shifted_X, map_add, map_add,
      laurentHom_deleted, eval_X]
    simp only [map_pow, map_mul, laurentHom_lc, laurentHom_lp, zpow_neg, zpow_one,
      deletePair, powerInput, replaceLetter, mul_pow]
    ring

variable [Infinite F] {P : I → MvPolynomial ℕ F} {wt : I → ℕ}

theorem BranchAtOne.at_lower (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) (u z : F) :
    shiftAt u z (P i) - P i ∈ strictBoxes F P wt i := by
  change (vertexShift u (P i)).eval (C z) - P i ∈ _
  rw [Polynomial.eval_eq_sum_range, ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos _)),
    vertexShift_coeff_zero, pow_zero, mul_one, add_sub_cancel_left]
  apply Submodule.sum_mem
  intro j hj
  rw [mul_comm, ← map_pow, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  exact boxSlice_strict P wt i (Nat.pos_of_ne_zero (mem_erase.mp hj).1) (h.shift_slice hw i u j)

theorem BranchAtOne.at_preserves (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) (u z : F) :
    strictBoxes F P wt i ≤ (strictBoxes F P wt i).comap (shiftAt u z) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, ⟨hj,hj'⟩, rfl⟩
  have H : strictBoxes F P wt j ≤ strictBoxes F P wt i := by
    apply Submodule.span_mono
    rintro _ ⟨l, ⟨hl,hl'⟩, rfl⟩
    exact ⟨l, ⟨hl.trans hj,hl'.trans hj'⟩, rfl⟩
  have HP : P j ∈ strictBoxes F P wt i := Submodule.subset_span ⟨j, ⟨hj,hj'⟩, rfl⟩
  change shiftAt u z (P j) ∈ strictBoxes F P wt i
  simpa only [sub_add_cancel] using (strictBoxes F P wt i).add_mem (H (h.at_lower hw j u z)) HP

theorem BranchAtOne.double_lower (h : BranchAtOne P wt) (hw : ∀ i, HasWeight (P i) (wt i))
    (i : I) (q z : F) :
    shiftAt q⁻¹ z (shiftAt q z⁻¹ (P i)) - P i ∈ strictBoxes F P wt i := by
  have H : shiftAt q⁻¹ z (shiftAt q z⁻¹ (P i) - P i) ∈ strictBoxes F P wt i :=
    h.at_preserves hw i q⁻¹ z (h.at_lower hw i q z⁻¹)
  rw [map_sub] at H
  simpa only [sub_add_sub_cancel] using
    (strictBoxes F P wt i).add_mem H (h.at_lower hw i q⁻¹ z)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

def evenTail (v : F) (A : ℕ → F) (n : ℕ) :=
  ∑ j ∈ range (n/2+1), v^j * A (n-2*j)

def pairCorrection (v : F) (n : ℕ) := if n % 2 = 0 then v^(n/2) else 0

theorem evenTail_step (v : F) (A : ℕ → F) (n : ℕ) :
    evenTail v A (n+2) = A (n+2) + v * evenTail v A n := by
  rw [evenTail, evenTail, show (n+2)/2 = n/2+1 by omega, sum_range_succ',
    pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, add_comm, mul_sum]
  refine congrArg (A (n+2) + ·) (sum_congr rfl fun j _ => ?_)
  rw [show n+2-2*(j+1) = n-2*j by omega, pow_succ', mul_assoc]

theorem pairCorrection_step (v : F) (n : ℕ) :
    pairCorrection v (n+2) = v * pairCorrection v n := by
  rw [pairCorrection, pairCorrection, show (n+2)%2 = n%2 by omega,
    show (n+2)/2 = n/2+1 by omega, pow_succ']
  split <;> simp

variable [CharZero F]

theorem ratioCoeff_vertex (p : ℕ → F) {v : F} (hv : v ≠ 1) (j : ℕ) :
    ratioCoeff p v j = Symmetric.dualRow 0 v (fun k => p (k+1)) j := by
  rw [← vertexA_ratio p hv, eval_vertexA]

omit [CharZero F] in
theorem correctedMode_pos_expansion (p : ℕ → F) {t : F} (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T : F) (n : ℕ) :
    correctedMode p t T n =
      evenTail t (ratioCoeff p t) n - T * pairCorrection t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [correctedMode_zero, evenTail, ratioCoeff, pairCorrection]
  | one =>
    simp [correctedMode_one p ht ht1, evenTail, ratioCoeff, pairCorrection,
      positiveW_one p (sub_ne_zero.mpr ht1.symm)]
  | more n h _ =>
    have H := correctedMode_step p ht T (n:ℤ)
    have Hs : spectrum p t T ((n:ℤ)+2) = positiveW p t (n+2) := by
      rw [show (n:ℤ)+2 = ((n+2:ℕ):ℤ) by omega]
      rfl
    rw [Hs, h] at H
    rw [evenTail_step, pairCorrection_step, Nat.cast_add, Nat.cast_ofNat,
      sub_eq_iff_eq_add.mp H, ratioCoeff, if_neg (by omega)]
    ring

theorem correctedMode_neg_expansion (p : ℕ → F) {t : F} (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T : F) (n : ℕ) :
    correctedMode p t T (-((n:ℤ)+2)) =
      T^2/t * evenTail t⁻¹ (ratioCoeff p t⁻¹) n - T/t * pairCorrection t⁻¹ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [correctedMode_neg_two p ht ht1, evenTail, ratioCoeff, pairCorrection]
    ring
  | one =>
    have hv : t⁻¹ ≠ 1 := mt inv_eq_one.mp ht1
    norm_num [correctedMode_neg_three p ht ht1, evenTail, ratioCoeff, pairCorrection,
      positiveW_one p (sub_ne_zero.mpr hv.symm)]
    ring
  | more n h _ =>
    let k := -(((n+2:ℕ):ℤ)+2)
    have H := correctedMode_step p ht T k
    have Hs : spectrum p t T (-((n:ℤ)+2)) = T^2/t * positiveW p t⁻¹ (n+2) := by
      rw [show -((n:ℤ)+2) = Int.negSucc (n+1) by omega]
      rfl
    rw [show k+2 = -((n:ℤ)+2) by unfold k; omega, Hs, h] at H
    rw [evenTail_step, pairCorrection_step, ratioCoeff, if_neg (by omega)]
    change correctedMode p t T k = _
    apply mul_left_cancel₀ ht
    rw [← sub_sub_cancel ((T^2/t)*evenTail t⁻¹ (ratioCoeff p t⁻¹) n -
      T/t*pairCorrection t⁻¹ n) (t * correctedMode p t T k), H]
    field_simp
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Symmetric Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F}

def infinityMode (p : ℕ → F) (t : F) : ℤ → F
  | .ofNat n => evenTail t (dualRow 0 t (fun k => p (k+1))) n
  | .negSucc _ => 0

def originMode (p : ℕ → F) (t T : F) : ℤ → F
  | .ofNat _ => 0
  | .negSucc 0 => 0
  | .negSucc (n+1) => -(T^2/t * evenTail t⁻¹ (dualRow 0 t⁻¹ (fun k => p (k+1))) n)

def correctionMode (t : F) : ℤ → F
  | .ofNat n => pairCorrection t n
  | .negSucc 0 => 0
  | .negSucc (n+1) => pairCorrection t⁻¹ n / t

theorem correctedMode_parts (p : ℕ → F) (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) (k : ℤ) :
    correctedMode p t T k = infinityMode p t k - originMode p t T k - T * correctionMode t k := by
  have he (v : F) (hv : v ≠ 1) :
      ratioCoeff p v = dualRow 0 v (fun j => p (j+1)) :=
    funext (ratioCoeff_vertex p hv)
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, correctedMode_pos_expansion p ht ht1, he t ht1]
    simp only [infinityMode, originMode, correctionMode, sub_zero]
  | negSucc n =>
    cases n with
    | zero =>
      simp only [infinityMode, originMode, correctionMode, mul_zero, sub_zero]
      exact correctedMode_neg_one p t T
    | succ n =>
      have h := correctedMode_neg_expansion p ht ht1 T n
      rw [he t⁻¹ (mt inv_eq_one.mp ht1), show -((n:ℤ)+2) = Int.negSucc (n+1) by omega] at h
      rw [h, infinityMode, originMode, correctionMode]
      ring

def extractMode (h : ℤ →₀ F) (A : ℤ → F) := h.sum fun k c => c * A k

theorem correctedSum_parts (p : ℕ → F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T : F) (h : ℤ →₀ F) :
    correctedSum p t T h = extractMode h (infinityMode p t) -
      extractMode h (originMode p t T) - T * extractMode h (correctionMode t) := by
  simp only [correctedSum, extractMode, Finsupp.sum, correctedMode_parts p ht ht1, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [Preorder I] {q t : F}

def rootShift (q z : F) (b : AddMonoidAlgebra F ℤ) (f : MvPolynomial ℕ F) :=
  (laurentAt b z / (1-q/z^2)) • (shiftAt q⁻¹ z (shiftAt q z⁻¹ f) - f)

theorem eval_rootShift (hq : q ≠ 0) {z : F} (hz : z ≠ 0) (hne : z^2 ≠ q)
    (b : AddMonoidAlgebra F ℤ) (f : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (rootShift q z b f) = laurentAt (b * differenceNumer hq (powerInput x) f) z := by
  have H := congrArg (laurentHom z hz) (differenceNumer_spec hq (powerInput x) f)
  rw [map_mul, eval_difference q z hz x f, poleFactor, map_sub, map_one, map_mul, map_pow,
    laurentHom_lc, laurentHom_lp, zpow_neg, zpow_one, inv_pow, ← div_eq_mul_inv] at H
  have hn : 1-q/z^2 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq (pow_ne_zero 2 hz)).mp hne.symm))
  rw [rootShift, smul_eq_C_mul, map_mul, eval_C, ← H,
    ← laurentHom_apply _ hz (b * _), map_mul, laurentHom_apply z hz b,
    ← mul_assoc, div_mul_cancel₀ _ hn]

variable [CharZero F]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [DecidableEq F] [Preorder I]
  {P : I → MvPolynomial ℕ F} {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ}

def boxEigen (q t Ω : F) (d : ℕ → ℕ) (n : ℕ) :=
  ((1-t)*(1-q)/q) * ∑ i ∈ range n, ∑ j ∈ range (d i),
    ((q^j*(t⁻¹)^i)⁻¹ - Ω*(q^j*(t⁻¹)^i))

end
end BCMacdonald.Ward

/-! A polynomial in parameters and power sums specializes to a finite
sum of fixed vectors with polynomial scalar coefficients. This gives
uniform support in any fixed basis, including the type A basis. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I M N σ : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N]

inductive PolyComb : ((σ → F) → M) → Prop
  | term (a : MvPolynomial σ F) (v : M) : PolyComb (fun x => eval x a • v)
  | add {f g} : PolyComb f → PolyComb g → PolyComb (fun x => f x + g x)

variable {f : (σ → F) → M}

theorem PolyComb.map (h : PolyComb f) (L : M →ₗ[F] N) :
    PolyComb (fun x => L (f x)) := by
  induction h with
  | term a v => simp only [map_smul]; exact .term a (L v)
  | add _ _ h g => simp only [map_add]; exact h.add g

theorem PolyComb.scale (h : PolyComb f) (p : MvPolynomial σ F) :
    PolyComb (fun x => eval x p • f x) := by
  induction h with
  | term a v => simpa only [map_mul, smul_smul] using PolyComb.term (p*a) v
  | add _ _ h g => simp only [smul_add]; exact h.add g

theorem PolyComb.coordinate (h : PolyComb f) (L : M →ₗ[F] F) :
    ∃ a : MvPolynomial σ F, ∀ x, L (f x) = eval x a := by
  induction h with
  | term a v =>
    exact ⟨a * C (L v), fun x => by simp [smul_eq_mul]⟩
  | add _ _ h g =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    exact ⟨a+b, fun x => by simp only [map_add, ha, hb]⟩

theorem PolyComb.uniform_support (h : PolyComb f) (P : Module.Basis I F M) :
    ∃ s : Finset I, ∀ x, (P.repr (f x)).support ⊆ s := by
  classical
  induction h with
  | term a v =>
    refine ⟨(P.repr v).support, fun x => ?_⟩
    simp only [map_smul]
    exact Finsupp.support_smul
  | add _ _ h g =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨a ∪ b, fun x => ?_⟩
    simp only [map_add]
    exact Finsupp.support_add.trans (Finset.union_subset_union (ha x) (hb x))

theorem PolyComb.of_joint [Infinite F] (w : MvPolynomial (σ ⊕ ℕ) F)
    (g : (σ → F) → MvPolynomial ℕ F)
    (he : ∀ x y, eval y (g x) = eval (Sum.elim x y) w) : PolyComb g := by
  suffices ∃ h : (σ → F) → MvPolynomial ℕ F, PolyComb h ∧
      ∀ x y, eval y (h x) = eval (Sum.elim x y) w by
    obtain ⟨h, hh, he'⟩ := this
    have hg : g = h := _root_.funext fun x => MvPolynomial.funext fun y =>
      (he x y).trans (he' x y).symm
    exact hg.symm ▸ hh
  clear he g
  induction w using MvPolynomial.induction_on with
  | C a =>
    exact ⟨_, .term 1 (C a), fun x y => by simp⟩
  | add a b ha hb =>
    obtain ⟨h, hh, he⟩ := ha
    obtain ⟨k, hk, ke⟩ := hb
    exact ⟨_, hh.add hk, fun x y => by simp only [map_add, he, ke]⟩
  | mul_X a i ha =>
    obtain ⟨h, hh, he⟩ := ha
    cases i with
    | inl i =>
      refine ⟨_, hh.scale (X i), fun x y => ?_⟩
      simp [smul_eq_C_mul, he, mul_comm]
    | inr i =>
      refine ⟨_, hh.map (LinearMap.mulRight F (X i)), fun x y => ?_⟩
      simp [he]

end
end BCMacdonald.Ward
