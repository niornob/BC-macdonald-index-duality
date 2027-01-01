import Proof.Coefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Separation.Hausdorff

/-! # The constant term in equation (1)

The first three grading coordinates count powers of q, t, v.
The last coordinate is the exponent vector in the Laurent variables.
At level j and root w put x = q^j z^w. The factors below expand
(1 - x)(1 - t v x) / ((1 - t x)(1 - v x)) in the flavor variables.
-/

namespace MacdonaldIndex
open SD3 AddMonoidAlgebra
noncomputable section

abbrev Degree (n : ℕ) := ℕ × ℕ × ℕ × Weight n
abbrev Poly (n : ℕ) := AddMonoidAlgebra ℤ (Degree n)

variable {n k a b : ℕ}

def factor (j : ℕ) (w : Weight n) (a b : ℕ) : Poly n :=
  (1 - single (j,0,0,w) 1) * (1 - single (j,1,1,w) 1) *
    (∑ r : Fin (a+1), (single (j,1,0,w) 1 : Poly n)^r.val) *
    (∑ s : Fin (b+1), (single (j,0,1,w) 1 : Poly n)^s.val)

def deg (j : ℕ) (w : Weight n) (x : Choice a b) : Degree n :=
  (j * Choice.height x, Choice.uDeg x, Choice.vDeg x,
    fun i => (Choice.height x : ℤ) * w i)

theorem expand (j : ℕ) (w : Weight n) (a b : ℕ) :
    factor j w a b =
    ∑ x : Choice a b, single (deg j w x) ((-1 : ℤ)^Choice.negCount x) := by
  have bit (p : Degree n) : (1 - single p 1 : Poly n) =
      ∑ d : Bool, single (d.toNat • p) ((-1 : ℤ)^d.toNat) := by
    rw [Fintype.sum_bool]
    simp [one_def, sub_eq_add_neg, add_comm, Finsupp.single_neg]
  rw [factor, bit, bit, mul_assoc, mul_assoc, Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [single_pow, single_mul_single, one_pow, mul_one, Choice.negCount, pow_add]
  congr 1
  ext i <;> simp [deg, Choice.uDeg, Choice.vDeg, Choice.height, Choice.negCount,
    nsmul_eq_mul] <;> ring

def read (n k a b : ℕ) : Poly n →+ ℤ where
  toFun p := p (k,a,b,0)
  map_zero' := rfl
  map_add' _ _ := rfl

def product (n : ℕ) (c : ℤ) (K A B : ℕ) : Poly n :=
  ∏ t : Site n K, factor t.2.val (root c t.1) A B

def rawCT (n : ℕ) (c : ℤ) (k a b : ℕ) : ℤ :=
  read n k a b (product n c k a b)

theorem product_coeff (n : ℕ) (c : ℤ) (k a b : ℕ) :
    rawCT n c k a b = SD3.coeff n c k a b := by
  unfold rawCT product
  simp_rw [expand]
  rw [Fintype.prod_sum, map_sum, SD3.coeff]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddMonoidAlgebra.prod_single, Finset.prod_pow_eq_pow_sum]
  have h : (∑ t : Site n k, deg t.2.val (root c t.1) (x t)) =
      (qDegree x,uDegree x,vDegree x,weight c x) := by
    ext i <;> simp [deg, qDegree, uDegree, vDegree, weight, Prod.fst_sum,
      Prod.snd_sum, Finset.sum_apply]
  rw [h]
  simp [read, single_apply, SD3.term, SD3.sign]

/-- Multiplication by any other factors preserves this coefficient equality. -/
private def Agree (k a b : ℕ) (p q : Poly n) : Prop :=
  ∀ r : Poly n, read n k a b (p*r) = read n k a b (q*r)

private theorem Agree.mul {p q u v : Poly n} (hp : Agree k a b p q)
    (hu : Agree k a b u v) : Agree k a b (p*u) (q*v) := by
  intro r
  rw [mul_assoc, hp, mul_left_comm, hu, mul_left_comm, mul_assoc]

private theorem Agree.prod {ι : Type*} (s : Finset ι) (f g : ι → Poly n)
    (h : ∀ i, Agree k a b (f i) (g i)) :
    Agree k a b (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

private theorem high (p : Degree n)
    (h : k < p.1 ∨ a < p.2.1 ∨ b < p.2.2.1) (r : Poly n) :
    read n k a b (single p 1 * r) = 0 := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, zero_add]
  | single d c =>
    change read n k a b (single p 1 * single d c) = 0
    rw [single_mul_single]
    have hn : p+d ≠ (k,a,b,0) := by
      intro he
      obtain ⟨e₁,e₂,e₃,_⟩ : p.1+d.1 = k ∧ p.2.1+d.2.1 = a ∧
          p.2.2.1+d.2.2.1 = b ∧ p.2.2.2+d.2.2.2 = 0 := by
        simpa only [Prod.mk.injEq, Prod.ext_iff, Prod.fst_add, Prod.snd_add] using he
      omega
    simp [read, hn]

private theorem geom (p : Degree n) {i j : ℕ} (h : i ≤ j)
    (hh : ∀ d : ℕ, i < d → k < d*p.1 ∨ a < d*p.2.1 ∨ b < d*p.2.2.1) :
    Agree k a b (∑ r : Fin (j+1), (single p 1 : Poly n)^r.val)
      (∑ r : Fin (i+1), (single p 1 : Poly n)^r.val) := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hj ih =>
    intro r
    rw [Fin.sum_univ_castSucc, add_mul, map_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih r, add_eq_left, single_pow, one_pow]
    apply high
    simpa [nsmul_eq_mul] using hh (j+1) (by omega)

private theorem factor_truncate (j : ℕ) (w : Weight n) {A B : ℕ}
    (ha : a ≤ A) (hb : b ≤ B) :
    Agree k a b (factor j w A B) (factor j w a b) := by
  unfold factor
  refine Agree.mul (Agree.mul (fun _ => rfl) (geom _ ha ?_)) (geom _ hb ?_)
  · intro d hd; exact Or.inr (Or.inl (by simpa using hd))
  · intro d hd; exact Or.inr (Or.inr (by simpa using hd))

private theorem factor_high {j : ℕ} (hj : k < j) (w : Weight n) :
    Agree k a b (factor j w a b) 1 := by
  have num (u v : ℕ) : Agree k a b (1 - single (j,u,v,w) 1 : Poly n) 1 := by
    intro r
    rw [sub_mul, map_sub, high _ (.inl hj), sub_zero]
  have den (u v c : ℕ) : Agree k a b
      (∑ i : Fin (c+1), (single (j,u,v,w) 1 : Poly n)^i.val) 1 := by
    have H := geom (k := k) (a := a) (b := b) (j,u,v,w) (Nat.zero_le c)
      (fun d hd => Or.inl (hj.trans_le (Nat.le_mul_of_pos_left j hd)))
    simpa using H
  simpa only [factor, one_mul] using
    (((num 0 0).mul (num 1 1)).mul (den 1 0 a)).mul (den 0 1 b)

private theorem levels (w : Weight n) {K : ℕ} (hk : k ≤ K) :
    Agree k a b (∏ j : Fin (K+1), factor j.val w a b)
      (∏ j : Fin (k+1), factor j.val w a b) := by
  induction K, hk using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ K h ih =>
    rw [Fin.prod_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, mul_one] using
      ih.mul (factor_high (j := K+1) (by omega) w)

/-- Every larger rectangular cutoff gives the same integer coefficient.
This is the coefficientwise meaning of the infinite products in (1). -/
theorem stable (n : ℕ) (c : ℤ) {K A B : ℕ} (hk : k ≤ K) (ha : a ≤ A) (hb : b ≤ B) :
    read n k a b (product n c K A B) = rawCT n c k a b := by
  have H : Agree k a b (product n c K A B) (product n c K a b) :=
    Agree.prod _ _ _ (fun t => factor_truncate t.2.val (root c t.1) ha hb)
  have G : Agree k a b (product n c K a b) (product n c k a b) := by
    unfold product
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    exact Agree.prod _ _ _ (fun t => levels (root c t) hk)
  simpa only [mul_one, rawCT] using (H 1).trans (G 1)

open Filter

/-- F_R of equation (1), with q,t,v indexed by 0,1,2. For each exponent
vector take the constant Laurent coefficient of the products with cutoff N.
The integer sequence is eventually constant by `stable`. -/
def F (n : ℕ) (c : ℤ) : MvPowerSeries (Fin 3) ℤ :=
  fun d => limUnder atTop fun N : ℕ =>
    read n (d 0) (d 1) (d 2) (product n c N N N)

/-- The coefficient of the full product is the finite signed sum. -/
theorem coeff_F (n : ℕ) (c : ℤ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (F n c) = SD3.coeff n c (d 0) (d 1) (d 2) := by
  change (limUnder atTop fun N : ℕ =>
    read n (d 0) (d 1) (d 2) (product n c N N N)) = _
  rw [← product_coeff]
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_atTop_of_eventually_const (i₀ := max (d 0) (max (d 1) (d 2)))
  intro N h
  obtain ⟨hk,hab⟩ := max_le_iff.mp h
  exact stable n c hk (max_le_iff.mp hab).1 (max_le_iff.mp hab).2

end
end MacdonaldIndex
