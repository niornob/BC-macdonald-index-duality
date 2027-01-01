import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Ring.Subring.Basic
import Proof.OperatorDegree
import Proof.Resonance

/-! Local form of the strict-chain argument. A marked diagram
contains the chosen box. At a singular step every child is unmarked.
Thus the whole recursion needs at most one clearing factor. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {ι F : Type*} [Field F]

theorem DeletionRows.local_bound (D : DeletionRows ι F) (A : Subring F)
    (p : F) (hp : p ∈ A) (mark : ι → Prop)
    (hm : ∀ i, ∀ j ∈ D.lower i, mark j → mark i)
    (he : ∀ i, ∀ j ∈ D.lower i, D.entry i j ∈ A)
    (hd : ∀ i, i ≠ D.empty → (D.diag i)⁻¹ ∈ A ∨
      (mark i ∧ p * (D.diag i)⁻¹ ∈ A ∧ ∀ j ∈ D.lower i, ¬mark j)) (i : ι) :
    p * D.moment i ∈ A ∧ (¬mark i → D.moment i ∈ A) := by
  induction hw : D.weight i using Nat.strong_induction_on generalizing i with
  | h w ih =>
    by_cases hz : i = D.empty
    · rw [hz, D.moment_empty,mul_one]
      exact ⟨hp, fun _ => A.one_mem⟩
    have hl (j) (hj : j ∈ D.lower i) :=
      ih (D.weight j) (by rw [← hw]; exact D.lt i j hj) j rfl
    have hs (h : ∀ j ∈ D.lower i, ¬mark j) :
        (∑ j ∈ D.lower i, D.entry i j * D.moment j) ∈ A :=
      A.sum_mem fun j hj => A.mul_mem (he i j hj) ((hl j hj).2 (h j hj))
    rw [D.moment_rec hz, div_eq_mul_inv]
    rcases hd i hz with h | ⟨hmark,hdp,hchild⟩
    · constructor
      · rw [← mul_assoc, mul_neg, Finset.mul_sum]
        apply A.mul_mem _ h
        apply A.neg_mem
        refine A.sum_mem fun j hj => ?_
        rw [mul_left_comm]
        exact A.mul_mem (he i j hj) (hl j hj).1
      · intro hn
        exact A.mul_mem (A.neg_mem (hs fun j hj hmark => hn (hm i j hj hmark))) h
    · constructor
      · rw [mul_left_comm]
        exact A.mul_mem (A.neg_mem (hs hchild)) hdp
      · exact fun hn => False.elim (hn hmark)

end
end BCMacdonald.Ward

/-! Local bound at an individual candidate pole. The coefficient
subfield K contains q,t. In the regular subring A every linear factor
centred at a different element of K is a unit. The conclusion controls
the full recursion without expanding its chains. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

theorem corner_subset {d : ℕ → ℕ} {n I J : ℕ} (hd : Antitone d)
    (hc : (I,J) ∈ diagramCells d n) :
    range (I+1) ×ˢ range (J+1) ⊆ diagramCells d n := by
  rw [mem_diagramCells] at hc
  rintro ⟨i,j⟩ hij
  simp only [mem_product,mem_range] at hij
  rw [mem_diagramCells]
  have hi := hd (show i ≤ I by omega)
  exact ⟨by omega,by omega⟩

variable {F ι : Type*} [Field F] [Algebra ℚ F] {q t Ω : F}

omit [Algebra ℚ F] in
theorem slope_mem {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K) (d : ℕ → ℕ) (n : ℕ) :
    boxFactor q t * cellWeightSum q t d n ∈ K := by
  have hc : boxFactor q t ∈ K := K.div_mem
    (K.mul_mem (K.sub_mem K.one_mem htK) (K.sub_mem K.one_mem hqK)) hqK
  exact K.mul_mem hc (K.sum_mem fun x _ => K.mul_mem (K.pow_mem hqK _) (K.pow_mem (K.inv_mem htK) _))

theorem DeletionRows.box_local_bound (D : DeletionRows ι F) (lam : ι → ℕ → ℕ)
    (cut : ι → ℕ) (hd : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ D.empty → (0,0) ∈ diagramCells (lam i) (cut i))
    (hl : ∀ i, ∀ j ∈ D.lower i, diagramCells (lam j) (cut j) ⊂ diagramCells (lam i) (cut i))
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hdiag : ∀ i, D.diag i = boxEigen q t Ω (lam i) (cut i))
    {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K)
    (I J : ℕ) (A : Subring F) (hk : ∀ x ∈ K, x ∈ A) (hΩ : Ω ∈ A)
    (hu : ∀ x ∈ K, x ≠ (q^J)⁻¹*t^I → (x-Ω)⁻¹ ∈ A)
    (he : ∀ i, ∀ j ∈ D.lower i, D.entry i j ∈ A) (i : ι) :
    ((q^J)⁻¹*t^I - Ω) * D.moment i ∈ A ∧
      ((I,J) ∉ diagramCells (lam i) (cut i) → D.moment i ∈ A) := by
  have hp := A.sub_mem (hk _ (K.mul_mem (K.inv_mem (K.pow_mem hqK J)) (K.pow_mem htK I))) hΩ
  refine D.local_bound A _ hp (fun i => (I,J) ∈ diagramCells (lam i) (cut i))
    (fun i j hj hmark => (hl i j hj).1 hmark) he ?_ i
  intro u hne'
  have h0 := hne u hne'
  have hS : (diagramCells (lam u) (cut u)).Nonempty := ⟨_,h0⟩
  have hs := hk _ (K.inv_mem (slope_mem hqK htK (lam u) (cut u)))
  have heq := (hdiag u).trans (boxEigen_linear h hS Ω)
  by_cases hz : diagRoot q t (lam u) (cut u) = (q^J)⁻¹*t^I
  · have hr := (boxEigen_resonance h hq1 ht1 (hd u) h0 I J).mp
      ((boxEigen_zero_iff h hq1 ht1 hS).mpr hz)
    right
    refine ⟨by change (I,J) ∈ diagramCells (lam u) (cut u); rw [hr]; simp, ?_, ?_⟩
    · rw [hz] at heq
      have hn := (mul_ne_zero_iff.mp (heq ▸ D.ne u hne' :
        (boxFactor q t * cellWeightSum q t (lam u) (cut u)) * ((q^J)⁻¹*t^I - Ω) ≠ 0)).2
      rw [heq,mul_inv,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
      exact hs
    · intro j hj hc
      exact (hl u j hj).2 (hr.symm ▸ corner_subset (hd j) hc)
  · left
    rw [heq, mul_inv]
    exact A.mul_mem hs (hu _ (diagRoot_mem hqK htK _ _) hz)

end
end BCMacdonald.Ward

/-! Apply the local argument directly to the coordinates of the
deleting operator, using monotonicity of the diagram indexing. -/
namespace BCMacdonald.Ward
noncomputable section

variable {F ι M : Type*} [Field F] [Algebra ℚ F] [Preorder ι] [AddCommGroup M] [Module F M]
  {q t Ω : F} {P : Module.Basis ι F M} {D : M →ₗ[F] M} {wt : ι → ℕ} {e : ι}
  {lam : ι → ℕ → ℕ} {cut : ι → ℕ}

theorem DeletingOperator.functional_box_bound
    (H : DeletingOperator P D wt (fun i => boxEigen q t Ω (lam i) (cut i)) e)
    (hd : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ e → (0,0) ∈ diagramCells (lam i) (cut i))
    (hm : Monotone fun i => diagramCells (lam i) (cut i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K)
    (I J : ℕ) (A : Subring F) (hk : ∀ x ∈ K, x ∈ A) (hΩ : Ω ∈ A)
    (hu : ∀ x ∈ K, x ≠ (q^J)⁻¹*t^I → (x-Ω)⁻¹ ∈ A)
    (he : ∀ i, ∀ j ∈ H.rows.lower i, H.rows.entry i j ∈ A) (i : ι) :
    ((q^J)⁻¹*t^I - Ω) * H.functional (P i) ∈ A ∧
      ((I,J) ∉ diagramCells (lam i) (cut i) → H.functional (P i) ∈ A) := by
  rw [H.functional_apply]
  refine H.rows.box_local_bound lam cut hd hne ?_ h hq1 ht1 (fun _ => rfl)
    hqK htK I J A hk hΩ hu he i
  intro u j hj
  refine ⟨hm (H.child_le u j hj), fun hs => ?_⟩
  have hle := Finset.card_le_card hs
  rw [hc, hc] at hle
  exact (not_le_of_gt (H.rows.lt u j hj)) hle

end
end BCMacdonald.Ward

/-! A basis-free filtration on power sums. The last constructor
allows arbitrary slack. Multiplication by one variable suffices
for inductions through the deleted alphabet. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

inductive RowBound : MvPolynomial ℕ F → ℕ → Prop where
  | const (a : F) : RowBound (C a) 0
  | add {f g : MvPolynomial ℕ F} {d : ℕ} : RowBound f d → RowBound g d → RowBound (f+g) d
  | step {f : MvPolynomial ℕ F} {d : ℕ} (i : ℕ) :
      RowBound f d → RowBound (f * X i) (d+(i+1))
  | mono {f : MvPolynomial ℕ F} {d e : ℕ} : RowBound f d → d ≤ e → RowBound f e

namespace RowBound
variable {f g : MvPolynomial ℕ F} {d e : ℕ}

theorem scalar (a : F) (hf : RowBound f d) : RowBound (C a * f) d := by
  induction hf with
  | const b => rw [← map_mul]; exact const _
  | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
  | step i _ h => rw [← mul_assoc]; exact step i h
  | mono _ hle h => exact h.mono hle

theorem mul (hf : RowBound f d) (hg : RowBound g e) : RowBound (f*g) (d+e) := by
  induction hg with
  | const a => rw [mul_comm,add_zero]; exact scalar _ hf
  | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
  | step i _ h => rw [← mul_assoc,← add_assoc]; exact step i h
  | mono _ hle h => exact h.mono (Nat.add_le_add_left hle d)

theorem one : RowBound (1 : MvPolynomial ℕ F) 0 := by simpa using const (1:F)

theorem zero (d : ℕ) : RowBound (0 : MvPolynomial ℕ F) d := by
  simpa using (const (0:F)).mono (Nat.zero_le d)

theorem var (i : ℕ) : RowBound (X i : MvPolynomial ℕ F) (i+1) := by
  simpa using step i (one (F := F))

theorem neg (hf : RowBound f d) : RowBound (-f) d := by
  simpa using scalar (-1) hf

theorem sub (hf : RowBound f d) (hg : RowBound g d) : RowBound (f-g) d := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial ℕ F}
    (h : ∀ i ∈ s, RowBound (p i) d) : RowBound (∑ i ∈ s, p i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end RowBound
end
end BCMacdonald.Ward

/-! Polynomial substitution on the alphabet of n reciprocal pairs.
A power sum p_(k+1) becomes a monic sum of Chebyshev polynomials
of ordinary degree k+1 in the pair coordinates y. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def pairGenerator (F : Type*) [Field F] (n k : ℕ) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, ((∑ j ∈ range (k+1), C ((cheb (2:F) 1 0 (k+1)).coeff j) * X i^j) + X i^(k+1))

def pairProjection (F : Type*) [Field F] (n : ℕ) :
    MvPolynomial ℕ F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval (pairGenerator F n)

theorem eval_pairGenerator (a : Fin n × Bool → F) (ha : ∀ i, a (i,true) * a (i,false) = 1)
    (k : ℕ) : eval (pairY a) (pairGenerator F n k) = pairPowers univ a k := by
  simp only [pairGenerator,pairPowers,map_sum,map_add,map_mul,map_pow,eval_C,eval_X,pairY]
  exact sum_congr rfl fun i _ => (pair_power_expand (ha i) k).symm

theorem eval_pairProjection (a : Fin n × Bool → F) (ha : ∀ i, a (i,true) * a (i,false) = 1)
    (f : MvPolynomial ℕ F) :
    eval (pairY a) (pairProjection F n f) = eval (pairPowers univ a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairProjection]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    rw [pairProjection,aeval_X,eval_pairGenerator a ha]

theorem pairGenerator_degree (F : Type*) [Field F] (n k : ℕ) :
    (pairGenerator F n k).totalDegree ≤ k+1 := by
  unfold pairGenerator
  refine totalDegree_finsetSum_le fun i _ =>
    (totalDegree_add _ _).trans (max_le ?_ (totalDegree_X_pow i (k+1)).le)
  refine totalDegree_finsetSum_le fun j hj => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,totalDegree_X_pow,zero_add]
  exact (mem_range.mp hj).le

theorem RowBound.pair_degree {p : MvPolynomial ℕ F} {d : ℕ} (h : RowBound p d) (n : ℕ) :
    (pairProjection F n p).totalDegree ≤ d := by
  induction h with
  | const a => simp [pairProjection]
  | add _ _ h1 h2 => rw [map_add]; exact (totalDegree_add _ _).trans (max_le h1 h2)
  | step i _ h =>
    rw [map_mul]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add h ?_)
    rw [pairProjection,aeval_X]
    exact pairGenerator_degree F n i
  | mono _ hle h => exact h.trans hle

end
end BCMacdonald.Ward

/-! Exact evaluation of both endpoint rows on a good pair alphabet.
The factor 1−t is retained throughout. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}

def endpointRow (q t : F) (n e r : ℕ) (ks : List ℕ) :=
  polynomialRow q t (t^n) (boundaryL q t e) r (pairProductPoly F (n-1) ks)

theorem eval_endpointRow {a : Fin n × Bool → F} (L : PairData a t)
    (q : F) {e : ℕ} (he : e = 0 ∨ e = 1) (r : ℕ) (ks : List ℕ) :
    eval (pairY a) (pairProjection F n (endpointRow q t n e r ks)) =
      (1-t) * elemRow (pairY a) q t e r ks := by
  have hw := wardRow_boundary L q e r (pairProductPoly F (n-1) ks)
  rw [Fintype.card_fin] at hw
  rw [eval_pairProjection a L.pair,endpointRow,← ps_pairPowers,wardRow_input L.t0 L.t1,hw]
  rcases he with rfl | rfl
  · rw [elemRow_testB L,Fintype.card_fin,if_pos rfl]
  · rw [elemRow_testC L,Fintype.card_fin,if_neg (by decide : (1:ℕ) ≠ 0)]

theorem eval_endpoint_cleared {a : Fin n × Bool → F} (L : PairData a t)
    (q : F) {e : ℕ} (he : e = 0 ∨ e = 1) (r : ℕ) (ks : List ℕ) :
    eval (pairY a) (deltaOn univ X * pairProjection F n (endpointRow q t n e r ks)) =
    eval (pairY a) (C (1-t) * clearedRow (Fin n) q t e r ks) := by
  rw [map_mul,eval_deltaOn,eval_endpointRow L q he,map_mul,eval_C,
    eval_clearedRow _ L.y_inj,mul_left_comm]

end
end BCMacdonald.Ward

/-! Infinitely many admissible pair sums over the base field.
Each fibre is contained in the roots of a quadratic. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

def goodPairSet {F : Type*} [Field F] (t : F) : Set F :=
  {y | ∃ x : F, x ≠ 0 ∧ x^2 ≠ 1 ∧ x^2 ≠ t ∧ (x⁻¹)^2 ≠ t ∧ y = x+x⁻¹}

theorem goodPairSet_infinite {F : Type*} [Field F] [Infinite F] (t : F) :
    (goodPairSet t).Infinite := by
  classical
  have hf (v : F) : {x : F | x^2 = v}.Finite := by
    have hn : (X^2-C v : Polynomial F) ≠ 0 := by
      intro he
      have hh := congrArg (fun p : Polynomial F => p.coeff 2) he
      simp [coeff_X_pow] at hh
    simpa [Polynomial.IsRoot, sub_eq_zero] using Polynomial.finite_setOf_isRoot hn
  have hA := ((((Set.finite_singleton (0:F)).union (hf 1)).union (hf t)).union
    (hf t⁻¹)).infinite_compl
  have hQ (y : F) : (X^2-C y*X+1 : Polynomial F) ≠ 0 := by
    intro he
    have hh := congrArg (Polynomial.eval (0:F)) he
    simp at hh
  intro him
  have hfin := him.biUnion (fun y _ => Polynomial.finite_setOf_isRoot (hQ y))
  apply hA
  apply hfin.subset
  intro x hx
  simp only [Set.mem_compl_iff,Set.mem_union,Set.mem_singleton_iff,Set.mem_setOf_eq,
    not_or] at hx
  obtain ⟨⟨⟨h0,h1⟩,ht⟩,hi⟩ := hx
  have hi' : (x⁻¹)^2 ≠ t := by
    rw [inv_pow]
    exact fun h => hi (by rw [← h,inv_inv])
  refine Set.mem_biUnion (show x+x⁻¹ ∈ goodPairSet t from ⟨x,h0,h1,ht,hi',rfl⟩) ?_
  simp only [Set.mem_setOf_eq,Polynomial.IsRoot,eval_add,eval_sub,eval_pow,eval_mul,
    eval_X,eval_C,eval_one,add_mul,inv_mul_cancel₀ h0]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

theorem deltaOn_X_ne (F : Type*) [Field F] (n : ℕ) :
    deltaOn univ (X : Fin n → MvPolynomial (Fin n) F) ≠ 0 := by
  intro h
  have hc := (deltaOn_leader F (univ : Finset (Fin n))).2
  rw [h] at hc
  simp at hc

theorem injective_of_deltaOn {y : Fin n → F}
    (h : deltaOn univ y ≠ 0) : Function.Injective y := by
  classical
  have houter : ∀ i ∈ (univ : Finset (Fin n)),
      (∏ j ∈ (univ : Finset (Fin n)), if i < j then y i-y j else 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    exact h
  have hfactor : ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
      (if i < j then y i-y j else 1) ≠ 0 := by
    intro i hi
    exact Finset.prod_ne_zero_iff.mp (houter i hi)
  intro i j hij
  by_contra hne
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hn := hfactor i (mem_univ i) j (mem_univ j)
    simp [hlt, hij] at hn
  · exact hne heq
  · have hn := hfactor j (mem_univ j) i (mem_univ i)
    simp [hgt, hij] at hn

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] {n : ℕ} {t : F}

def pairNodes (x : Fin n → F) (i : Fin n × Bool) : F :=
  if i.2 then x i.1 else (x i.1)⁻¹

theorem pairNodes_data (hn : 0 < n) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (x : Fin n → F)
    (hx : ∀ i, x i ≠ 0 ∧ (x i)^2 ≠ 1 ∧ (x i)^2 ≠ t ∧ ((x i)⁻¹)^2 ≠ t)
    (hy : Function.Injective (fun i => x i + (x i)⁻¹)) :
    PairData (pairNodes x) t := by
  refine ⟨?_, ?_, ?_, ht, ht1, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩⟩
  · intro i j hij
    have hsum : x i.1 + (x i.1)⁻¹ = x j.1 + (x j.1)⁻¹ := by
      have hnode (z : Fin n × Bool) :
          pairNodes x z + (pairNodes x z)⁻¹ = x z.1 + (x z.1)⁻¹ := by
        rcases z with ⟨a, b⟩
        cases b <;> simp [pairNodes,add_comm]
      rw [← hnode i, ← hnode j, hij]
    rcases i with ⟨a, bi⟩
    rcases j with ⟨b, bj⟩
    have hab : a = b := hy hsum
    subst b
    have hbool : bi = bj := by
      cases bi <;> cases bj
      · rfl
      · have heq : (x a)⁻¹ = x a := by simpa [pairNodes] using hij
        have hh := congrArg (fun z => z * x a) heq
        exact False.elim ((hx a).2.1 (by simpa [pow_two, inv_mul_cancel₀ (hx a).1] using hh.symm))
      · have heq : x a = (x a)⁻¹ := by simpa [pairNodes] using hij
        have hh := congrArg (fun z => z * x a) heq
        exact False.elim ((hx a).2.1 (by simpa [pow_two, inv_mul_cancel₀ (hx a).1] using hh))
      · rfl
    exact congrArg (fun b => (a, b)) hbool
  · intro i
    change pairNodes x (i, true) * pairNodes x (i, false) = 1
    simp [pairNodes, (hx i).1]
  · intro i
    by_cases h : i.2
    · simpa [pairNodes, h] using (hx i.1).2.2.1
    · simpa [pairNodes, h] using (hx i.1).2.2.2

end
end BCMacdonald.Ward

/-! No extension of the coefficient field is required. Pair sums
avoiding the exceptional points form an infinite grid, and the
nonzero Vandermonde permits comparison on distinct nodes. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {t : F}

theorem pairY_ext (hn : 0 < n) (ht : t ≠ 0) (ht1 : t ≠ 1)
    {p q : MvPolynomial (Fin n) F}
    (h : ∀ a : Fin n × Bool → F, PairData a t → eval (pairY a) p = eval (pairY a) q) :
    p = q := by
  apply MvPolynomial.funext
  intro y
  have H := dense_avoid (fun _ : Fin n => goodPairSet t) (fun _ => goodPairSet_infinite t)
    y (deltaOn_X_ne F n)
  rw [← sub_eq_zero,← map_sub]
  apply H
  rintro z ⟨hz,hv⟩
  rw [eval_deltaOn] at hv
  have hm (i : Fin n) : z i ∈ goodPairSet t := hz i (Set.mem_univ _)
  unfold goodPairSet at hm
  simp only [Set.mem_setOf_eq] at hm
  choose x hx using hm
  have hx' (i) := (hx i).2.2.2.2
  have he : z = fun i => x i + (x i)⁻¹ := funext hx'
  have hinj := injective_of_deltaOn hv
  rw [he] at hinj
  have L := pairNodes_data hn ht ht1 x (fun i =>
    ⟨(hx i).1,(hx i).2.1,(hx i).2.2.1,(hx i).2.2.2.1⟩) hinj
  have hpair : z = pairY (pairNodes x) := by
    funext i
    simp [pairY,pairNodes,hx']
  rw [hpair,map_sub,h _ L,sub_self]

theorem endpoint_cleared (hn : 0 < n) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (q : F) {e : ℕ} (he : e = 0 ∨ e = 1) (r : ℕ) (ks : List ℕ) :
    deltaOn univ X * pairProjection F n (endpointRow q t n e r ks) =
      C (1-t) * clearedRow (Fin n) q t e r ks :=
  pairY_ext hn ht ht1 (fun _ L => eval_endpoint_cleared L q he r ks)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

theorem powerNumerL_sum {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    powerNumerL q r =
      ∑ j ∈ Finset.range r, lc (q^(r-1-j)) * lp ((2:ℤ) - r + 2*j) := by
  classical
  rw [powerNumerL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j < r := Finset.mem_range.mp hj
  let m := r-1-j
  have hpow : (lc q * lp (-1))^m = lc (q^m) * lp (-(m:ℤ)) := by
    rw [mul_pow, map_pow, lp_pow]
    congr 1
    simp
  rw [hpow, lp_pow, mul_one]
  calc
    lp 1 * (lp (j:ℤ) * (lc (q^m) * lp (-(m:ℤ)))) =
        lc (q^m) * ((lp 1 * lp (j:ℤ)) * lp (-(m:ℤ))) := by ac_rfl
    _ = lc (q^m) * lp (1+(j:ℤ)+(-(m:ℤ))) := by rw [lp_mul, lp_mul]
    _ = lc (q^(r-1-j)) * lp ((2:ℤ)-r+2*j) := by
      have he : (1:ℤ)+(j:ℤ)+(-(m:ℤ)) = (2:ℤ)-r+2*j := by
        dsimp [m]
        omega
      rw [he]

theorem powerNumerL_bounds {r j : ℕ} (hj : j < r) :
    (2:ℤ) - r ≤ 2 - r + 2*j ∧
      (2:ℤ) - r + 2*j ≤ r ∧
      ((2:ℤ) - r + 2*j = r ↔ j+1=r) ∧
      ((2:ℤ) - r + 2*j = 2-r ↔ j=0) := by
  omega

end BCMacdonald.Ward

/-! Boundary coefficients are indexed by the nonnegative exponent of
z⁻¹. Only the two endpoints enter the highest weight. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

def boundaryExpansion (u : ℕ → F) : AddMonoidAlgebra F ℤ :=
  ∑ i ∈ range 5, lc (u i) * lp (-(i:ℤ))

def IsQuartic (b : AddMonoidAlgebra F ℤ) (p : F) : Prop :=
  ∃ u : ℕ → F, u 0 = 1 ∧ u 4 = p ∧ b = boundaryExpansion u

theorem quartic_of_coeffs (a b c d : F) :
    IsQuartic (1 + lc a * lp (-1) + lc b * lp (-1)^2 +
      lc c * lp (-1)^3 + lc d * lp (-1)^4) d := by
  let u : ℕ → F := fun i =>
    match i with
    | 0 => 1
    | 1 => a
    | 2 => b
    | 3 => c
    | _ => d
  refine ⟨u,rfl,rfl,?_⟩
  have he (i : ℕ) : (lp (-(i:ℤ)) : AddMonoidAlgebra F ℤ) = lp (-1)^i := by
    rw [lp_pow,mul_neg_one]
  simp only [boundaryExpansion,he,sum_range_succ,sum_range_zero,zero_add,u,map_one,
    pow_zero,pow_one,one_mul]

theorem fourNumerL_quartic (a b c d : F) : IsQuartic (fourNumerL a b c d) (a*b*c*d) := by
  convert quartic_of_coeffs (-(a+b+c+d)) (a*b+a*c+a*d+b*c+b*d+c*d)
    (-(a*b*c+a*b*d+a*c*d+b*c*d)) (a*b*c*d) using 1
  simp only [fourNumerL,map_neg,map_add,map_mul]
  ring

theorem boundaryL_quartic (q t : F) (e : ℕ) :
    IsQuartic (boundaryL q t e) (if e = 0 then q*t else q*t^2) := by
  rw [boundaryL]
  split
  · convert quartic_of_coeffs (1-t) (-t-q) (-(1-t)*q) (q*t) using 1
    simp only [map_neg,map_mul,map_sub,map_one]
    ring
  · convert quartic_of_coeffs 0 (-t-q*t) 0 (q*t^2) using 1
    simp only [map_neg,map_mul,map_sub,map_zero,map_pow]
    ring

end
end BCMacdonald.Ward

/-! A slice is a single Laurent mode before the deleted substitution.
The substitution acts by a three-term recurrence on these slices. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F ι : Type*} [Field F] [Fintype ι]

def rowSlice (t T : F) (k : ℤ) (f : MvPolynomial ℕ F) (x : ℕ → F) :=
  modeMap (powerInput x) t T (lp k * liftDeleted (powerInput x) f)

theorem rowSlice_const (t T : F) (k : ℤ) (a : F) (x : ℕ → F) :
    rowSlice t T k (C a) x = a * correctedMode (powerInput x) t T k := by
  rw [rowSlice,liftDeleted,eval₂Hom_C,mul_comm,modeMap_lc_mul,modeMap_lp]

theorem rowSlice_add (t T : F) (k : ℤ) (f g : MvPolynomial ℕ F) (x : ℕ → F) :
    rowSlice t T k (f+g) x = rowSlice t T k f x + rowSlice t T k g x := by
  simp only [rowSlice,map_add,mul_add]

theorem rowSlice_step (t T : F) (k : ℤ) (f : MvPolynomial ℕ F) (i : ℕ) (x : ℕ → F) :
    rowSlice t T k (f*X i) x = x i * rowSlice t T k f x -
      rowSlice t T (k+((i:ℤ)+1)) f x - rowSlice t T (k-((i:ℤ)+1)) f x := by
  have he : liftDeleted (powerInput x) (X i) =
      lc (x i) - lp ((i:ℤ)+1) - lp (-((i:ℤ)+1)) := by
    rw [liftDeleted,eval₂Hom_X',lp_pow,lp_pow]
    simp [powerInput]
  unfold rowSlice
  rw [map_mul (liftDeleted (powerInput x)),he,mul_comm (liftDeleted _ f), ← mul_assoc, mul_sub,mul_sub,
    mul_comm (lp k) (lc _),lp_mul,lp_mul,sub_mul,sub_mul,mul_assoc (lc _),
    map_sub,map_sub,modeMap_lc_mul,sub_eq_add_neg k]

def sliceCombo (t : F) (c T : ι → F) (k : ℤ) (f : MvPolynomial ℕ F) (x : ℕ → F) :=
  ∑ i, c i * rowSlice t (T i) k f x

theorem sliceCombo_step (t : F) (c T : ι → F) (k : ℤ) (f : MvPolynomial ℕ F)
    (i : ℕ) (x : ℕ → F) :
    sliceCombo t c T k (f*X i) x = x i * sliceCombo t c T k f x -
      sliceCombo t c T (k+((i:ℤ)+1)) f x - sliceCombo t c T (k-((i:ℤ)+1)) f x := by
  simp only [sliceCombo,rowSlice_step,mul_sub,sum_sub_distrib,Finset.mul_sum]
  congr 2
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end
end BCMacdonald.Ward

/-! Evaluation witnesses for the filtration. The weight index counts
p_j with weight j, and X i denotes p_(i+1). -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def RowFn (h : (ℕ → F) → F) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial ℕ F, RowBound p d ∧ ∀ x, eval x p = h x

namespace RowFn
variable {f g : (ℕ → F) → F} {d e : ℕ}

theorem const (a : F) (d : ℕ) : RowFn (fun _ => a) d :=
  ⟨C a, (RowBound.const a).mono (Nat.zero_le _), fun _ => eval_C a⟩

theorem mono (hf : RowFn f d) (hle : d ≤ e) : RowFn f e := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.mono hle,he⟩

theorem add (hf : RowFn f d) (hg : RowFn g d) : RowFn (fun x => f x + g x) d := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p+q,hp.add hq,fun x => by rw [map_add,he,hh]⟩

theorem sub (hf : RowFn f d) (hg : RowFn g d) : RowFn (fun x => f x - g x) d := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p-q,hp.sub hq,fun x => by rw [map_sub,he,hh]⟩

theorem scalar (a : F) (hf : RowFn f d) : RowFn (fun x => a * f x) d := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨C a * p,hp.scalar a,fun x => by rw [map_mul,eval_C,he]⟩

theorem step (i : ℕ) (hf : RowFn f d) : RowFn (fun x => x i * f x) (d+(i+1)) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p*X i,hp.step i,fun x => by rw [map_mul,he,eval_X,mul_comm]⟩

theorem sum {ι : Type*} {s : Finset ι} {p : ι → (ℕ → F) → F}
    (h : ∀ i ∈ s, RowFn (p i) d) : RowFn (fun x => ∑ i ∈ s, p i x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound [Infinite F] {p : MvPolynomial ℕ F} (h : RowFn (fun x => eval x p) d) :
    RowBound p d := by
  obtain ⟨q,hq,he⟩ := h
  exact (MvPolynomial.funext he : q = p) ▸ hq

end RowFn

theorem vertexA_bound (v : F) (n : ℕ) : RowBound (vertexA v n) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [vertexA_zero]
      exact RowBound.one
    rw [vertexA, if_neg hn]
    apply RowBound.scalar
    apply RowBound.sum
    intro i hi
    have hl := mem_range.mp hi
    rw [dif_pos hl]
    exact ((ih i hl).mul ((RowBound.var (F := F) (n-i-1)).scalar _)).mono (by omega)

end
end BCMacdonald.Ward

/-! A sharp filtration rule for a linear combination of modes.
The surplus positive and negative modes disappear independently
when the corresponding scalar sum vanishes. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [Fintype ι] {t : F}

theorem evenTail_bound (ht1 : t ≠ 1) (n : ℕ) :
    RowFn (fun x => evenTail t (ratioCoeff (powerInput x) t) n) n := by
  unfold evenTail
  refine RowFn.sum (p := fun j x => t^j * ratioCoeff (powerInput x) t (n-2*j)) ?_
  intro j _
  apply RowFn.scalar
  refine ⟨vertexA t (n-2*j),(vertexA_bound _ _).mono (by omega),fun x => ?_⟩
  dsimp only
  rw [eval_vertexA,ratioCoeff_vertex _ ht1]
  rfl

theorem modeCombo_bound (ht : t ≠ 0) (ht1 : t ≠ 1) (c T : ι → F) (k : ℤ) (w : ℕ)
    (hp : (w:ℤ) < k → ∑ i, c i = 0)
    (hn : k < -(w:ℤ)-2 → ∑ i, c i * (T i)^2 = 0) :
    RowFn (fun x => ∑ i, c i * correctedMode (powerInput x) t (T i) k) w := by
  rcases k with n | n
  · simp only [Int.ofNat_eq_natCast,correctedMode_pos_expansion _ ht ht1,
      mul_sub,sum_sub_distrib,← sum_mul]
    apply RowFn.sub _ (RowFn.const _ _)
    by_cases h : n ≤ w
    · exact ((evenTail_bound ht1 n).mono h).scalar _
    · rw [hp (by change (w:ℤ) < (n:ℤ); omega)]
      simp only [zero_mul]
      exact RowFn.const _ _
  · cases n with
    | zero =>
      simp only [show Int.negSucc 0 = -1 from rfl,correctedMode_neg_one,mul_zero,
        Finset.sum_const_zero]
      exact RowFn.const _ _
    | succ n =>
      simp only [show Int.negSucc (n+1) = -((n:ℤ)+2) by omega,
        correctedMode_neg_expansion _ ht ht1,mul_sub,sum_sub_distrib,
        div_eq_mul_inv,← mul_assoc, ← sum_mul]
      apply RowFn.sub _ (RowFn.const _ _)
      by_cases h : n ≤ w
      · exact ((evenTail_bound (mt inv_eq_one.mp ht1) n).mono h).scalar _
      · rw [hn (by omega)]
        simp only [zero_mul]
        exact RowFn.const _ _

end
end BCMacdonald.Ward

/-! A deleted multiplier can spend any part of its weight either
on a Laurent shift or on power sums left in the coefficient. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [Fintype ι] {t : F}

theorem sliceCombo_bound (ht : t ≠ 0) (ht1 : t ≠ 1) (c T : ι → F)
    {f : MvPolynomial ℕ F} {d : ℕ} (hf : RowBound f d) (k : ℤ) (w : ℕ)
    (hp : (w:ℤ) < k → ∑ i, c i = 0)
    (hn : k < -(w:ℤ)-2 → ∑ i, c i * (T i)^2 = 0) :
    RowFn (sliceCombo t c T k f) (d+w) := by
  induction hf generalizing k w with
  | const a =>
    have he : sliceCombo t c T k (C a) =
        fun x => a * ∑ i, c i * correctedMode (powerInput x) t (T i) k := by
      funext x
      simp only [sliceCombo,rowSlice_const,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [he,zero_add]
    exact (modeCombo_bound ht ht1 c T k w hp hn).scalar a
  | add h1 h2 ih1 ih2 =>
    unfold sliceCombo
    simp only [rowSlice_add,mul_add,sum_add_distrib]
    exact (ih1 k w hp hn).add (ih2 k w hp hn)
  | mono _ hle ih =>
    exact (ih k w hp hn).mono (Nat.add_le_add_right hle w)
  | @step f d i _ ih =>
    have ha := (ih k w hp hn).step i
    have hb := ih (k+((i:ℤ)+1)) (w+(i+1)) (fun h => hp (by omega)) (fun h => hn (by omega))
    have hc := ih (k-((i:ℤ)+1)) (w+(i+1)) (fun h => hp (by omega)) (fun h => hn (by omega))
    rw [show d+w+(i+1) = d+(i+1)+w by omega] at ha
    rw [show d+(w+(i+1)) = d+(i+1)+w by omega] at hb hc
    rw [show sliceCombo t c T k (f*X i) = _ from funext (sliceCombo_step t c T k f i)]
    exact (ha.sub hb).sub hc

end
end BCMacdonald.Ward

/-! A finite double sum of deleted slices. Only the highest and
lowest powers can contribute above weight d+r−1. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [Fintype ι]

theorem rowExpansion (q t T : F) (u : ℕ → F) (r : ℕ) (f : MvPolynomial ℕ F) (x : ℕ → F) :
    wardRow (powerInput x) q t T (boundaryExpansion u) r f =
    ∑ i ∈ range 5, ∑ j ∈ range r, q^(r-1-j) *
      (u i * rowSlice t T ((2:ℤ)-r+2*j-i) f x) := by
  rw [wardRow,testNumerL,boundaryExpansion,powerNumerL_sum,sum_mul,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rowSlice,← modeMap_lc_mul,← modeMap_lc_mul]
  congr 1
  rw [show (2:ℤ)-r+2*j-i = -(i:ℤ)+(2-r+2*j) by omega,← lp_mul (-(i:ℤ)) (2-r+2*j)]
  ac_rfl

theorem rowExpansion_sum (q t : F) (c T : ι → F) (u : ι → ℕ → F)
    (r : ℕ) (f : MvPolynomial ℕ F) (x : ℕ → F) :
    eval x (∑ a, C (c a) * polynomialRow q t (T a) (boundaryExpansion (u a)) r f) =
    ∑ i ∈ range 5, ∑ j ∈ range r, q^(r-1-j) *
      sliceCombo t (fun a => c a * u a i) T ((2:ℤ)-r+2*j-i) f x := by
  simp only [map_sum,map_mul,eval_C,eval_polynomialRow,rowExpansion,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sliceCombo,mul_sum]
  exact sum_congr rfl fun a _ => by ring

variable [CharZero F] {t : F}

theorem rowCombo_bound (q : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (c T : ι → F) (u : ι → ℕ → F) {r d w : ℕ} (hw : r ≤ w+1)
    (hp : w < r → ∑ a, c a * u a 0 = 0)
    (hn : w < r → ∑ a, c a * u a 4 * (T a)^2 = 0)
    {f : MvPolynomial ℕ F} (hf : RowBound f d) :
    RowBound (∑ a, C (c a) * polynomialRow q t (T a) (boundaryExpansion (u a)) r f) (d+w) := by
  apply RowFn.bound
  simp only [rowExpansion_sum]
  apply RowFn.sum
  intro i hi
  apply RowFn.sum
  intro j hj
  apply RowFn.scalar
  have hi' := mem_range.mp hi
  obtain ⟨hl,hu,_⟩ := powerNumerL_bounds (mem_range.mp hj)
  apply sliceCombo_bound ht ht1 _ _ hf
  · intro h
    have hi0 : i = 0 := by omega
    subst i
    exact hp (by omega)
  · intro h
    have hi4 : i = 4 := by omega
    subst i
    exact hn (by omega)

end
end BCMacdonald.Ward

/-! Affine dependence on the two endpoint coefficients modulo
lower weight. This includes all partial deletions in the multiplier. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F} {f : MvPolynomial ℕ F} {r d : ℕ}

theorem polynomialRow_bound (q : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T : F) {b : AddMonoidAlgebra F ℤ} {p : F} (hb : IsQuartic b p)
    (r : ℕ) (hf : RowBound f d) : RowBound (polynomialRow q t T b r f) (d+r) := by
  obtain ⟨u,_,_,rfl⟩ := hb
  have H := rowCombo_bound q ht ht1 (fun _ : Unit => 1) (fun _ => T) (fun _ => u)
    (r := r) (w := r) (by omega) (by omega) (by omega) hf
  simpa using H

theorem polynomialRow_affine (q : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T S U : F) {B B₀ B₁ : AddMonoidAlgebra F ℤ} {p p₀ p₁ : F}
    (hB : IsQuartic B p) (h0 : IsQuartic B₀ p₀) (h1 : IsQuartic B₁ p₁)
    (a b : F) (hs : a+b = 1) (hw : a*(S^2*p₀) + b*(U^2*p₁) = T^2*p)
    (hr : 0 < r) (hf : RowBound f d) :
    RowBound (polynomialRow q t T B r f -
      (C a * polynomialRow q t S B₀ r f + C b * polynomialRow q t U B₁ r f)) (d+r-1) := by
  obtain ⟨u,hu,hu',rfl⟩ := hB
  obtain ⟨v,hv,hv',rfl⟩ := h0
  obtain ⟨z,hz,hz',rfl⟩ := h1
  have hp : ∑ i : Fin 3, ![1,-a,-b] i * ![u,v,z] i 0 = 0 := by
    simp [Fin.sum_univ_succ,hu,hv,hz]
    linear_combination -hs
  have hn : ∑ i : Fin 3, ![1,-a,-b] i * ![u,v,z] i 4 * (![T,S,U] i)^2 = 0 := by
    simp [Fin.sum_univ_succ,hu',hv',hz']
    linear_combination -hw
  have H := rowCombo_bound q ht ht1 ![1,-a,-b] ![T,S,U] ![u,v,z] (r := r) (w := r-1)
    (by omega) (fun _ => hp) (fun _ => hn) hf
  rw [show d+r-1 = d+(r-1) by omega]
  convert H using 1
  simp [Fin.sum_univ_succ]
  ring

end
end BCMacdonald.Ward
