import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.MvPolynomial
import Proof.Resonance

/-! The additional ordinary letter as a polynomial over the power-sum ring. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def letterShift : MvPolynomial ℕ F →+* Polynomial (MvPolynomial ℕ F) :=
  eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.C (X i) + Polynomial.X^(i+1)

theorem letterShift_C (c : F) :
    letterShift (C c) = Polynomial.C (C c) := by
  rw [letterShift, eval₂Hom_C, RingHom.comp_apply]

theorem letterShift_X (F : Type*) [Field F] (i : ℕ) :
    letterShift (X i : MvPolynomial ℕ F) =
      Polynomial.C (X i) + Polynomial.X^(i+1) := by
  rw [letterShift, eval₂Hom_X']

theorem letterShift_coeff_mul_X (f : MvPolynomial ℕ F) (i n : ℕ) :
    (letterShift (f * X i)).coeff n = (letterShift f).coeff n * X i +
      if i+1 ≤ n then (letterShift f).coeff (n-(i+1)) else 0 := by
  rw [map_mul, letterShift_X, mul_add, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']

theorem eval_letterShift (x : ℕ → F) (z : F) (f : MvPolynomial ℕ F) :
    Polynomial.eval₂ (eval x) z (letterShift f) = eval (x + Alphabet.letter z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [letterShift_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, letterShift_X, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, eval_X, eval_X]
    rfl

theorem letterShift_zero [Infinite F] (f : MvPolynomial ℕ F) :
    (letterShift f).coeff 0 = f := by
  apply MvPolynomial.funext
  intro x
  have he := eval_letterShift x 0 f
  rw [← Polynomial.eval_map, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at he
  have hz : Alphabet.letter (0:F) = 0 := by funext i; simp [Alphabet.letter]
  rw [hz, add_zero] at he
  exact he

end
end BCMacdonald.Ward

/-! Invert the triangular Newton transformation. Variable n is now the
elementary function e_{n+1}. The polynomial below recovers p_{n+1}. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def powerOfE (F : Type*) [Field F] (n : ℕ) : MvPolynomial ℕ F :=
  C ((-1:F)^n) * (C ((n+1 : ℕ) : F) * X n -
    ∑ i ∈ range n, if _h : i < n then X i * (C ((-1:F)^(n-(i+1))) *
      powerOfE F (n-(i+1))) else 0)
termination_by n
decreasing_by omega

theorem powerOfE_eq (F : Type*) [Field F] (n : ℕ) :
    C ((-1:F)^n) * powerOfE F n = C ((n+1 : ℕ) : F) * X n -
      ∑ i ∈ range n, X i * (C ((-1:F)^(n-(i+1))) * powerOfE F (n-(i+1))) := by
  rw [powerOfE, ← mul_assoc, ← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one,
    one_mul]
  congr 1
  exact sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)

theorem powerOfE_left (E : ℕ → MvPolynomial ℕ F)
    (h : ∀ n : ℕ, C ((n+1 : ℕ) : F) * E n = C ((-1:F)^n) * X n +
      ∑ i ∈ range n, E i * (C ((-1:F)^(n-(i+1))) * X (n-(i+1)))) (n : ℕ) :
    aeval E (powerOfE F n) = X n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg (aeval E) (powerOfE_eq F n)
    simp only [map_mul, aeval_C, map_sub, aeval_X, map_sum, algebraMap_eq] at he
    have hn : C ((-1:F)^n) ≠ (0 : MvPolynomial ℕ F) := by simp
    apply mul_left_cancel₀ hn
    rw [he, h, add_sub_assoc, add_eq_left, sub_eq_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ih _ (by omega : n-(i+1) < n)]

theorem powerOfE_right [CharZero F] (E : ℕ → MvPolynomial ℕ F)
    (h : ∀ n : ℕ, C ((n+1 : ℕ) : F) * E n = C ((-1:F)^n) * X n +
      ∑ i ∈ range n, E i * (C ((-1:F)^(n-(i+1))) * X (n-(i+1)))) (n : ℕ) :
    aeval (powerOfE F) (E n) = X n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg (aeval (powerOfE F)) (h n)
    simp only [map_mul, aeval_C, map_add, aeval_X, map_sum, algebraMap_eq] at he
    have hn : C ((n+1 : ℕ) : F) ≠ (0 : MvPolynomial ℕ F) := by
      exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    apply mul_left_cancel₀ hn
    rw [he, powerOfE_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

def altP (F : Type*) [Field F] :
    MvPolynomial ℕ F →ₐ[F] MvPolynomial ℕ F :=
  aeval fun i => C ((-1:F)^i) * X i

def ordinaryE (F : Type*) [Field F] (n : ℕ) := altP F (vertexA 0 n)

theorem ordinaryE_zero (F : Type*) [Field F] : ordinaryE F 0 = 1 := by
  simp [ordinaryE, vertexA_zero]

private theorem eval_altP {F : Type*} [Field F] (x : ℕ → F) (f : MvPolynomial ℕ F) :
    eval x (altP F f) = eval (fun i => (-1:F)^i * x i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [altP]
  | add f g hf hg => simp only [map_add, hf, hg, map_add]
  | mul_X f i hf =>
      rw [map_mul, eval_mul, hf]
      have hx : eval x (altP F (X i : MvPolynomial ℕ F)) = (-1:F)^i * x i := by
        simp [altP]
      rw [hx, eval_mul, eval_X]

theorem eval_ordinaryE {F : Type*} [Field F] [CharZero F]
    (x : ℕ → F) (n : ℕ) : eval x (ordinaryE F n) = Symmetric.elementary x n := by
  rw [ordinaryE, eval_altP, eval_vertexA]
  have hinv : Alphabet.omegaMap 0 0 (fun i => (-1:F)^i * x i) = x := by
    funext i
    simp only [Alphabet.omegaMap, Shifts.scale, zero_pow (Nat.succ_ne_zero i), sub_zero, div_one,
      mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  simp [Symmetric.dualRow, hinv]

theorem letter_ordinaryE {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    letterShift (ordinaryE F (n+1)) =
      Polynomial.C (ordinaryE F (n+1)) + Polynomial.C (ordinaryE F n) * Polynomial.X := by
  apply shift_poly_ext
  intro x z
  rw [eval_letterShift]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_X]
  simp only [eval_ordinaryE]
  simpa [mul_comm] using (Symmetric.elementary_add x z n)

end
end BCMacdonald.Ward

/-! The elementary column products form a basis over the original
scalar field. No finite rank or ambient extension is needed. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable (F : Type*) [Field F] [CharZero F]

theorem ordinaryE_newton (n : ℕ) :
    C ((n+1 : ℕ) : F) * ordinaryE F (n+1) = C ((-1:F)^n) * X n +
      ∑ i ∈ range n, ordinaryE F (i+1) * (C ((-1:F)^(n-(i+1))) * X (n-(i+1))) := by
  have he := congrArg (altP F) (vertexA_newton (0:F) (n+1))
  have hC (a : F) : altP F (C a) = C a := by simp [altP]
  have hX (i : ℕ) : altP F (X i) = C ((-1:F)^i) * X i := by simp [altP]
  simp only [map_mul, hC, map_sum, hX] at he
  rw [ordinaryE, he, sum_range_succ', add_comm]
  congr 1
  · simp [vertexA_zero]
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have hz : n+1-(i+1) ≠ 0 := by omega
    rw [zero_pow hz, sub_zero, map_one, one_mul, show n+1-(i+1)-1=n-(i+1) by omega]
    rfl

def elementaryChange : MvPolynomial ℕ F ≃ₐ[F] MvPolynomial ℕ F :=
  AlgEquiv.ofAlgHom (aeval fun n : ℕ => ordinaryE F (n+1)) (aeval (powerOfE F))
    (by
      ext n : 1
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
      exact powerOfE_left (fun i => ordinaryE F (i+1)) (ordinaryE_newton F) n)
    (by
      ext n : 1
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
      exact powerOfE_right (fun i => ordinaryE F (i+1)) (ordinaryE_newton F) n)

def columnBasis : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F) :=
  (MvPolynomial.basisMonomials ℕ F).map (elementaryChange F).toLinearEquiv

theorem columnBasis_apply (d : ℕ →₀ ℕ) :
    columnBasis F d = ∏ j ∈ d.support, ordinaryE F (j+1) ^ d j := by
  change aeval (fun j : ℕ => ordinaryE F (j+1)) (monomial d 1) = _
  rw [aeval_monomial, map_one, one_mul]
  rfl

theorem columnBasis_empty : columnBasis F 0 = 1 := by simp [columnBasis_apply]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

def colTailD : (ℕ →₀ ℕ) →+ (ℕ →₀ ℕ) :=
  Finsupp.comapDomain.addMonoidHom Nat.succ_injective

def colRow (d : ℕ →₀ ℕ) (i : ℕ) :=
  ∑ j ∈ d.support, if i ≤ j then d j else 0

def colSize (d : ℕ →₀ ℕ) := ∑ j ∈ d.support, d j * (j+1)

theorem colTailD_apply (d : ℕ →₀ ℕ) (i : ℕ) : colTailD d i = d (i+1) := by
  simp [colTailD, Finsupp.comapDomain_apply]

theorem colRow_zero (d : ℕ →₀ ℕ) : colRow d 0 = ∑ j ∈ d.support, d j := by
  simp [colRow]

theorem colTailD_image (d : ℕ →₀ ℕ) :
    (colTailD d).support.image Nat.succ = d.support.erase 0 := by
  ext j
  cases j with
  | zero => simp
  | succ j => simp [colTailD_apply]

theorem col_tail_sum (d : ℕ →₀ ℕ) (f : ℕ → ℕ) (h : f 0 = 0) :
    ∑ j ∈ d.support, f j = ∑ j ∈ (colTailD d).support, f (j+1) := by
  calc
    _ = ∑ j ∈ d.support.erase 0, f j := by
      symm
      refine sum_subset (erase_subset _ _) fun j hj hj' => ?_
      have he : j = 0 := by simpa [hj] using hj'
      exact he.symm ▸ h
    _ = _ := by rw [← colTailD_image, sum_image Nat.succ_injective.injOn]

theorem colRow_succ (d : ℕ →₀ ℕ) (i : ℕ) :
    colRow d (i+1) = colRow (colTailD d) i := by
  unfold colRow
  rw [col_tail_sum d _ (by simp)]
  simp [colTailD_apply]

theorem colRow_split (d : ℕ →₀ ℕ) (i : ℕ) :
    colRow d i = d i + colRow d (i+1) := by
  have he : d i = ∑ j ∈ d.support, if i = j then d j else 0 := by
    by_cases h : d i = 0 <;> simp [h]
  unfold colRow
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

theorem colSize_split (d : ℕ →₀ ℕ) : colSize d = colRow d 0 + colSize (colTailD d) := by
  have he : ∑ j ∈ d.support, d j * j = colSize (colTailD d) := by
    rw [col_tail_sum d _ (by simp)]
    simp [colSize, colTailD_apply]
  rw [colRow_zero, ← he, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_succ, Nat.add_comm]

theorem colRow_injective : Function.Injective colRow := by
  intro d e h
  ext i
  have hd := colRow_split d i
  rw [h] at hd
  have he := colRow_split e i
  omega

theorem colTailD_unique {d e : ℕ →₀ ℕ} (ht : colTailD d = colTailD e)
    (hh : colRow d 0 = colRow e 0) : d = e := by
  apply colRow_injective
  funext i
  cases i with
  | zero => exact hh
  | succ i => rw [colRow_succ, colRow_succ, ht]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset

variable {R ι : Type*} [CommRing R]

theorem prod_degree_head (s : Finset ι) (p : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha' := h a (by simp)
      have hs : ∀ i ∈ s, (p i).natDegree ≤ d i := fun i hi => h i (by simp [hi])
      have ⟨hd, hc⟩ := ih hs
      simp only [prod_insert ha, sum_insert ha]
      constructor
      · exact (Polynomial.natDegree_mul_le_of_le ha' hd)
      · simpa only [hc] using Polynomial.coeff_mul_add_eq_of_natDegree_le ha' hd

theorem pow_degree_head (p : Polynomial R) (m d : ℕ) (h : p.natDegree ≤ d) :
    (p^m).natDegree ≤ m*d ∧ (p^m).coeff (m*d) = (p.coeff d)^m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Nat.succ_mul]
      constructor
      · exact (Polynomial.natDegree_mul_le_of_le ih.1 h)
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 h]
        rw [ih.2]
        ring

end BCMacdonald.Ward

/-! Type A (6). A column of height j+1 has additional-letter degree
at most one with coefficient e_j. Their product records the tail. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable (F : Type*) [Field F] [CharZero F]

theorem columnBasis_tail (d : ℕ →₀ ℕ) :
    (∏ j ∈ d.support, ordinaryE F j ^ d j) = columnBasis F (colTailD d) := by
  calc
    _ = ∏ j ∈ d.support.erase 0, ordinaryE F j ^ d j := by
      symm
      refine prod_subset (erase_subset _ _) fun j hj hj' => ?_
      have he : j = 0 := by simpa [hj] using hj'
      rw [he, ordinaryE_zero, one_pow]
    _ = _ := by
      rw [← colTailD_image, prod_image Nat.succ_injective.injOn, columnBasis_apply]
      simp only [colTailD_apply]

theorem letter_ordinaryE_head (j : ℕ) :
    (letterShift (ordinaryE F (j+1))).natDegree ≤ 1 ∧
      (letterShift (ordinaryE F (j+1))).coeff 1 = ordinaryE F j := by
  rw [letter_ordinaryE]
  constructor
  · exact Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  · simp [Polynomial.coeff_add, Polynomial.coeff_C]

theorem columnBasis_head (d : ℕ →₀ ℕ) :
    (letterShift (columnBasis F d)).natDegree ≤ colRow d 0 ∧
      (letterShift (columnBasis F d)).coeff (colRow d 0) = columnBasis F (colTailD d) := by
  have hp (j : ℕ) := pow_degree_head (letterShift (ordinaryE F (j+1))) (d j) 1
    (letter_ordinaryE_head F j).1
  simp only [mul_one] at hp
  have he := prod_degree_head d.support (fun j => (letterShift (ordinaryE F (j+1))) ^ d j)
    (fun j => d j) (fun j _ => (hp j).1)
  rw [columnBasis_apply, map_prod, colRow_zero, ← columnBasis_tail]
  simp only [map_pow]
  refine ⟨he.1, he.2.trans ?_⟩
  refine prod_congr rfl fun j _ => ?_
  rw [(hp j).2, (letter_ordinaryE_head F j).2]

end
end BCMacdonald.Ward

/-! Row lengths and padding of a partition indexed by multiplicities
of elementary generators. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

theorem colRow_antitone (d : ℕ →₀ ℕ) : Antitone (colRow d) := by
  intro i j hij
  apply sum_le_sum
  intro k _
  split_ifs <;> omega

theorem colRow_pos {d : ℕ →₀ ℕ} (h : d ≠ 0) : 0 < colRow d 0 := by
  by_contra! hz
  apply h
  apply colRow_injective
  funext k
  have hh := colRow_antitone d (Nat.zero_le k)
  have he : colRow 0 k = 0 := by simp [colRow]
  omega

theorem colSize_pos {d : ℕ →₀ ℕ} (h : d ≠ 0) : 0 < colSize d := by
  rw [colSize_split]
  exact Nat.add_pos_left (colRow_pos h) _

theorem colTailD_lt {d : ℕ →₀ ℕ} (h : d ≠ 0) : colSize (colTailD d) < colSize d := by
  have := colRow_pos h
  have := colSize_split d
  omega

theorem colRow_padding (d : ℕ →₀ ℕ) (j : ℕ) (hj : colSize d ≤ j) :
    colRow d j = 0 := by
  induction j generalizing d with
  | zero => have := colSize_split d; omega
  | succ j ih =>
    by_cases h : d = 0
    · simp [h,colRow]
    rw [colRow_succ]
    exact ih _ (by have := colTailD_lt h; omega)

theorem colRow_sum (d : ℕ →₀ ℕ) (n : ℕ) (hn : colSize d ≤ n) :
    ∑ i ∈ range n, colRow d i = colSize d := by
  induction n generalizing d with
  | zero => simp [Nat.eq_zero_of_le_zero hn]
  | succ n ih =>
    by_cases h : d = 0
    · simp [h,colRow,colSize]
    rw [sum_range_succ', add_comm, colSize_split d]
    simp_rw [colRow_succ]
    rw [ih _ (by have := colTailD_lt h; omega)]

theorem colDiagram_card (d : ℕ →₀ ℕ) :
    (diagramCells (colRow d) (colSize d)).card = colSize d := by
  rw [diagramCells, card_biUnion]
  · have he (i : ℕ) : ((range (colRow d i)).image (fun j => (i,j))).card = colRow d i := by
      rw [card_image_of_injective _ (fun j k h => (Prod.mk.inj h).2), card_range]
    simp_rw [he]
    exact colRow_sum d _ le_rfl
  · intro i _ j _ hij
    simp [Finset.disjoint_left,hij.symm]

end
end BCMacdonald.Ward

/-! No cancellation of the largest first part. Its distinct tails
recover the whole leading block of column coordinates. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def letterLinear (F : Type*) [Field F] (k : ℕ) :
    Module.End F (MvPolynomial ℕ F) where
  toFun p := (letterShift p).coeff k
  map_add' p r := by rw [map_add, Polynomial.coeff_add]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, map_mul, letterShift_C, Polynomial.coeff_C_mul]

variable [CharZero F]

theorem column_coord_head (p : MvPolynomial ℕ F) (d : ℕ →₀ ℕ)
    (h : ∀ j ∈ ((columnBasis F).repr p).support, colRow j 0 ≤ colRow d 0) :
    (columnBasis F).coord (colTailD d) ((letterShift p).coeff (colRow d 0)) =
      (columnBasis F).coord d p := by
  classical
  let B := columnBasis F
  let L := (B.coord (colTailD d)).comp (letterLinear F (colRow d 0))
  change L p = B.coord d p
  rw [← B.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul, map_smul]
  congr 1
  change B.coord (colTailD d) ((letterShift (columnBasis F j)).coeff (colRow d 0)) = B.coord d (B j)
  rcases (h j hj).eq_or_lt with he|hl
  · rw [← he, (columnBasis_head F j).2]
    by_cases hjd : j = d
    · subst j
      simp [B, Module.Basis.coord_apply]
    have hne : colTailD j ≠ colTailD d := fun ht => hjd (colTailD_unique ht he)
    simp [B, Module.Basis.coord_apply, hjd, hne]
  · have hjd : j ≠ d := fun hjd => hl.ne (by rw [hjd])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((columnBasis_head F j).1.trans_lt hl), map_zero]
    simp [Module.Basis.coord_apply, hjd]

theorem column_coord_degree (p : MvPolynomial ℕ F) (d : ℕ →₀ ℕ)
    (hd : (columnBasis F).coord d p ≠ 0) :
    colRow d 0 ≤ (letterShift p).natDegree := by
  let s := ((columnBasis F).repr p).support
  have hm : d ∈ s := Finsupp.mem_support_iff.mpr hd
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => colRow k 0) ⟨d,hm⟩
  apply (hmax d hm).trans
  by_contra! hlt
  have he := column_coord_head p j hmax
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero] at he
  exact Finsupp.mem_support_iff.mp hj he.symm

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

private theorem eval_letter_vertexA {v z : F} (hv : v ≠ 1) (hz : z ≠ 0) (n : ℕ) :
    eval (Alphabet.letter z) (vertexA v n) =
      if n = 0 then 1 else (1-v)*z^n := by
  by_cases hn : n = 0
  · simp [hn, vertexA_zero]
  have h := vertexA_finite ({()}:Finset Unit) (fun _ => z)
    (by intro a ha b hb; cases a; cases b; intro _; rfl)
    (by intro a ha; exact hz) hv n
  have heq : ordinaryPowers ({()}:Finset Unit) (fun _ => z) = Alphabet.letter z := by
    funext j
    simp [ordinaryPowers, Alphabet.letter]
  rw [← heq, h]
  simp [hn, weight]

theorem eval_vertexA_letter {v : F} (hv : v ≠ 1) (x : ℕ → F) (z : F) (n : ℕ) :
    eval (x + Alphabet.letter z) (vertexA v n) =
      ∑ k ∈ range (n+1), (if k = 0 then 1 else (1-v)*z^k) *
        eval x (vertexA v (n-k)) := by
  by_cases hz : z = 0
  · subst z
    have hletter : Alphabet.letter (0:F) = 0 := by
      funext j
      simp [Alphabet.letter]
    rw [hletter, add_zero]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp [eval_vertexA]
    · intro k hk hk0
      simp [hk0]
  · rw [eval_vertexA, Kernel.dualRow_add]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hk' : n+1-1-k = n-k := by omega
    have hk'' : n-(n-k) = k := by omega
    rw [hk', hk'']
    rw [← eval_vertexA v x (n-k), ← eval_vertexA v (Alphabet.letter z) k]
    rw [eval_letter_vertexA hv hz]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp [hk0]
      ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem letter_vertex_coeff (u : F) (f : MvPolynomial ℕ F) (i j : ℕ) :
    (letterShift ((vertexShift u f).coeff j)).coeff i =
      (vertexShift u ((letterShift f).coeff i)).coeff j := by
  induction f using MvPolynomial.induction_on generalizing i j with
  | C a =>
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [letterShift_C, vertexShift_C, Polynomial.coeff_C, hi, hj]
  | add f g hf hg =>
      simp only [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f k ih =>
      have hC (p : MvPolynomial ℕ F) (a : F) (l : ℕ) :
          (letterShift (p * C a)).coeff l = (letterShift p).coeff l * C a := by
        rw [map_mul, letterShift_C, Polynomial.coeff_mul_C]
      by_cases hi : k+1 ≤ i <;> by_cases hj : k+1 ≤ j <;>
        simp only [vertexShift_coeff_mul_X, letterShift_coeff_mul_X, hi, hj, if_true,
          if_false, map_add, Polynomial.coeff_add, hC, map_zero, Polynomial.coeff_zero, ih] <;> ring

end
end BCMacdonald.Ward

/-! The one-letter expansion of the multiplier R, with a cutoff
built into the same modeFactor used by vertexMode. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {v : F}

theorem letter_vertexA_coeff (hv : v ≠ 1) (j k : ℕ) :
    (letterShift (vertexA v j)).coeff k = C (if k = 0 then 1 else 1-v) * modeFactor v k j := by
  have he : letterShift (vertexA v j) =
      ∑ i ∈ range (j+1), Polynomial.C (C (if i = 0 then 1 else 1-v) * vertexA v (j-i)) *
        Polynomial.X^i := by
    apply shift_poly_ext
    intro x z
    rw [eval_letterShift, eval_vertexA_letter hv, Polynomial.eval₂_finset_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, eval_C]
    by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg hi, if_neg hi]
      ring
  rw [he, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ j
  · have hm : k ∈ range (j+1) := mem_range.mpr (Nat.lt_succ_of_le hk)
    simp [hm, modeFactor, hk]
  · have hm : k ∉ range (j+1) := fun h => hk (Nat.le_of_lt_succ (mem_range.mp h))
    simp [hm, modeFactor, hk]

theorem letter_vertex_term (hv : v ≠ 1) (u : F) (f : MvPolynomial ℕ F) (j l : ℕ) :
    (letterShift (modeFactor v 0 j * (vertexShift u f).coeff j)).coeff l =
      ∑ k ∈ range (l+1), C (if k = 0 then 1 else 1-v) *
        (modeFactor v k j * (vertexShift u ((letterShift f).coeff (l-k))).coeff j) := by
  rw [show modeFactor v 0 j = vertexA v j by simp [modeFactor], map_mul,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun k _ => by rw [letter_vertexA_coeff hv, letter_vertex_coeff, mul_assoc]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def modeExtract (v : F) (k : ℕ) (p : Polynomial (MvPolynomial ℕ F)) :=
  p.sum fun j c => modeFactor v k j * c

theorem modeExtract_add (v : F) (k : ℕ) (p r : Polynomial (MvPolynomial ℕ F)) :
    modeExtract v k (p+r) = modeExtract v k p + modeExtract v k r := by
  rw [modeExtract, modeExtract, modeExtract]
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp)
    (fun j a b => by simp [mul_add])

theorem modeExtract_monomial (v : F) (k i : ℕ) (a : MvPolynomial ℕ F) :
    modeExtract v k (Polynomial.C a * Polynomial.X^i) = modeFactor v k i * a := by
  rw [modeExtract, Polynomial.C_mul_X_pow_eq_monomial]
  simp [Polynomial.sum_monomial_index]

theorem modeExtract_mul_X_pow (v : F) (k i : ℕ)
    (p : Polynomial (MvPolynomial ℕ F)) :
    modeExtract v (k+i) (p * Polynomial.X^i) = modeExtract v k p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [add_mul, modeExtract_add, hp, hr, modeExtract_add]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
        modeExtract_monomial, modeExtract_monomial]
      congr 1
      by_cases h : k ≤ n
      · simp [modeFactor, h]
        congr 1
        omega
      · have h' : ¬ k+i ≤ n+i := by omega
        simp [modeFactor, h, h']

end
end BCMacdonald.Ward

/-! Type A §2. On the diagonal of the two letter variables the added
letter cancels the subtraction from the vertex shift. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem letter_diagonal (x : ℕ → F) (z u : F) :
    replaceLetter x z u + Alphabet.letter z = x + Alphabet.letter (u*z) := by
  rw [replaceLetter_add, add_right_comm, replaceLetter_back]

theorem letter_sum_eval (x : ℕ → F) (z : F) (f : MvPolynomial ℕ F)
    {n : ℕ} (hn : (letterShift f).natDegree ≤ n) :
    eval (x + Alphabet.letter z) f =
      ∑ i ∈ range (n+1), eval x ((letterShift f).coeff i) * z^i := by
  rw [← eval_letterShift]
  exact Polynomial.eval₂_eq_sum_range' (eval x) (Nat.lt_succ_of_le hn) z

theorem letter_diagonal_sum [Infinite F] (u : F) (f : MvPolynomial ℕ F)
    {n : ℕ} (hn : (letterShift f).natDegree ≤ n) :
    (∑ i ∈ range (n+1), vertexShift u ((letterShift f).coeff i) * Polynomial.X^i) =
      ∑ i ∈ range (n+1), Polynomial.C (C (u^i) * (letterShift f).coeff i) * Polynomial.X^i := by
  apply shift_poly_ext
  intro x z
  simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, eval_vertexShift,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, eval_C]
  rw [← letter_sum_eval (replaceLetter x z u) z f hn, letter_diagonal,
    letter_sum_eval x (u*z) f hn]
  exact sum_congr rfl fun _ _ => by rw [mul_pow]; ring

theorem coeff_comp_linear (a : F) (p : Polynomial F) (i : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff i = a^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hr,
      Polynomial.coeff_add, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split
    · subst i; ring
    · simp

theorem letter_coeff_weight [Infinite F] {f : MvPolynomial ℕ F} {d : ℕ}
    (hw : HasWeight f d) (i : ℕ) (x : ℕ → F) (a : F) :
    a^i * eval (fun k => a^(k+1)*x k) ((letterShift f).coeff i) =
      a^d * eval x ((letterShift f).coeff i) := by
  let y := fun k : ℕ => a^(k+1)*x k
  have he : ((letterShift f).map (eval y)).comp (Polynomial.C a * Polynomial.X) =
      Polynomial.C (a^d) * (letterShift f).map (eval x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro z _
    rw [Set.mem_setOf, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_map, eval_letterShift, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_map, eval_letterShift, ← hw]
    congr 2
    funext k
    simp [y, Alphabet.letter, mul_pow, mul_add]
  have hc := congrArg (fun p : Polynomial F => p.coeff i) he
  simpa only [coeff_comp_linear, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    y] using hc

end
end BCMacdonald.Ward

/-! The auxiliary diagonal convolution in Type A (5). -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F ι : Type*} [Field F]

theorem modeExtract_sum (v : F) (n : ℕ) (s : Finset ι)
    (p : ι → Polynomial (MvPolynomial ℕ F)) :
    modeExtract v n (∑ i ∈ s, p i) = ∑ i ∈ s, modeExtract v n (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modeExtract]
  | insert i s hi ih => rw [sum_insert hi, modeExtract_add, ih, sum_insert hi]

theorem vertex_letter_sum [Infinite F] (u v : F) (f : MvPolynomial ℕ F)
    {n : ℕ} (hn : (letterShift f).natDegree ≤ n) :
    (∑ k ∈ range (n+1), vertexMode u v k ((letterShift f).coeff (n-k))) =
      C (u^n) * (letterShift f).coeff n := by
  have he := congrArg (modeExtract v n) (letter_diagonal_sum u f hn)
  rw [modeExtract_sum, modeExtract_sum] at he
  rw [← sum_range_reflect]
  calc
    _ = ∑ i ∈ range (n+1), modeExtract v n
        (vertexShift u ((letterShift f).coeff i) * Polynomial.X^i) := by
      refine sum_congr rfl fun i hi => ?_
      have hil : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hh := modeExtract_mul_X_pow v (n-i) i (vertexShift u ((letterShift f).coeff i))
      rw [Nat.sub_add_cancel hil] at hh
      rw [hh, Nat.add_sub_cancel, Nat.sub_sub_self hil]
      rfl
    _ = _ := by
      rw [he, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
      · rw [modeExtract_monomial]
        simp [modeFactor, vertexA_zero]
      · intro i hi hne
        have hni : ¬ n ≤ i := by have := mem_range.mp hi; omega
        rw [modeExtract_monomial]
        simp [modeFactor, hni]

end
end BCMacdonald.Ward

/-! Equations (4) and (5) of the type A proof. The first is a
coefficient identity in every degree, the second is valid at and
above any bound on the degree in the added letter. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {v : F}

theorem letter_vertex_convolution (hv : v ≠ 1) (u : F) (f : MvPolynomial ℕ F) (l : ℕ) :
    (letterShift (vertexMode u v 0 f)).coeff l =
      ∑ k ∈ range (l+1), C (if k = 0 then 1 else 1-v) *
        vertexMode u v k ((letterShift f).coeff (l-k)) := by
  let d := fun k : ℕ => (vertexShift u ((letterShift f).coeff (l-k))).natDegree
  let n := (vertexShift u f).natDegree + (range (l+1)).sup d + 1
  have hn : (vertexShift u f).natDegree < n := by unfold n; omega
  rw [vertexMode_range u v 0 f hn, map_sum, Polynomial.finset_sum_coeff]
  simp_rw [letter_vertex_term hv u f]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hdk : d k < n := by
    have := le_sup (f := d) hk
    unfold n
    omega
  rw [vertexMode_range u v k _ hdk, mul_sum]

theorem letter_vertex_low (hv : v ≠ 1) (u : F) (f : MvPolynomial ℕ F) (l : ℕ) :
    (letterShift (vertexMode u v 0 f)).coeff l =
      vertexMode u v 0 ((letterShift f).coeff l) + C (1-v) *
      ∑ k ∈ range l, vertexMode u v (k+1) ((letterShift f).coeff (l-(k+1))) := by
  rw [letter_vertex_convolution hv, sum_range_succ', mul_sum, add_comm]
  simp only [Nat.succ_ne_zero, if_false, if_true, Nat.sub_zero, map_one, one_mul]

theorem letter_vertex_high (hv : v ≠ 1) (u : F) (f : MvPolynomial ℕ F) {m : ℕ}
    (hm : (letterShift f).natDegree ≤ m) :
    (letterShift (vertexMode u v 0 f)).coeff m =
      C v * vertexMode u v 0 ((letterShift f).coeff m) +
        C (1-v) * (C (u^m) * (letterShift f).coeff m) := by
  rw [letter_vertex_low hv, ← vertex_letter_sum u v f hm, sum_range_succ', Nat.sub_zero,
    map_sub, map_one]
  ring

theorem letter_vertex_degree (hv : v ≠ 1) (u : F) (f : MvPolynomial ℕ F) :
    (letterShift (vertexMode u v 0 f)).natDegree ≤ (letterShift f).natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  rw [letter_vertex_high hv u f hl.le, Polynomial.coeff_eq_zero_of_natDegree_lt hl]
  change C v * vertexLinear u v 0 0 + _ = _
  simp

end
end BCMacdonald.Ward

/-! In a fixed first-part block, the top-letter identity reduces
every coordinate to the corresponding coordinate on tails. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {v : F}

def colEigen (u v : F) (d : ℕ →₀ ℕ) := vertexEigen u v (colRow d) (colSize d)

omit [CharZero F] in
theorem colEigen_rec (u v : F) (d : ℕ →₀ ℕ) :
    colEigen u v d = v * colEigen u v (colTailD d) + (1-v)*u^(colRow d 0) := by
  have ht : colSize (colTailD d) ≤ colSize d := by have := colSize_split d; omega
  unfold colEigen
  rw [← vertexEigen_stable _ _ _ (colRow_padding d) (Nat.le_succ (colSize d)),
    ← vertexEigen_stable _ _ _ (colRow_padding (colTailD d)) ht, vertexEigen, vertexEigen,
    sum_range_succ', pow_zero, one_mul]
  have he : (∑ i ∈ range (colSize d), v^(i+1) * (u^(colRow d (i+1))-1)) =
      v * ∑ i ∈ range (colSize d), v^i * (u^(colRow (colTailD d) i)-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [colRow_succ, pow_succ']; ring
  rw [he]
  ring

def colEntry (u v : F) (d e : ℕ →₀ ℕ) :=
  (columnBasis F).coord e (vertexMode u v 0 (columnBasis F d))

theorem colEntry_first_le (hv : v ≠ 1) (u : F) {d e : ℕ →₀ ℕ} (h : colEntry u v d e ≠ 0) :
    colRow e 0 ≤ colRow d 0 :=
  (column_coord_degree _ e h).trans ((letter_vertex_degree hv u _).trans (columnBasis_head F d).1)

theorem colEntry_block (hv : v ≠ 1) (u : F) {d e : ℕ →₀ ℕ} (he : colRow e 0 = colRow d 0) :
    colEntry u v d e = v * colEntry u v (colTailD d) (colTailD e) +
      (1-v)*u^(colRow d 0) * (columnBasis F).coord (colTailD e) (columnBasis F (colTailD d)) := by
  let p := vertexMode u v 0 (columnBasis F d)
  have hh (j) (hj : j ∈ ((columnBasis F).repr p).support) : colRow j 0 ≤ colRow e 0 := by
    rw [he]
    exact colEntry_first_le hv u (d := d) (Finsupp.mem_support_iff.mp hj)
  have h := column_coord_head p e hh
  unfold p at h
  rw [he, letter_vertex_high hv _ _ (columnBasis_head F d).1, (columnBasis_head F d).2] at h
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  exact h.symm

theorem colEntry_diag (hv : v ≠ 1) (u : F) (d : ℕ →₀ ℕ) :
    colEntry u v d d = colEigen u v d := by
  induction d using WellFounded.induction (measure colSize).wf with
  | h d ih =>
    rw [colEntry_block hv u rfl]
    have hc : (columnBasis F).coord (colTailD d) (columnBasis F (colTailD d)) = 1 := by
      simp [Module.Basis.coord_apply]
    rw [hc, mul_one]
    by_cases hz : d = 0
    · subst d
      have h := colEntry_block (d := 0) hv u rfl
      rw [map_zero, show colRow 0 0 = 0 by simp [colRow], pow_zero, mul_one,
        show (columnBasis F).coord 0 (columnBasis F 0) = 1 by simp [Module.Basis.coord_apply], mul_one] at h
      rw [map_zero, show colRow 0 0 = 0 by simp [colRow], pow_zero, mul_one, ← h]
      have h1 : colEntry u v 0 0 = 1 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hv.symm)
        linear_combination h
      simp [h1,colEigen,vertexEigen,colSize]
    · rw [ih _ (colTailD_lt hz), ← colEigen_rec]

end
end BCMacdonald.Ward
