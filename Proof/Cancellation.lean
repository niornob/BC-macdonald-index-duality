import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Proof.Coefficients

namespace SD3

abbrev Coefficients := ℕ → ℕ → ℕ → ℤ

/-- Coefficient of q^N v^b after u = q^m. Only used at positive m. -/
def specialize (f : Coefficients) (m N b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N / m + 1), f (N - m * i) i b

theorem specialize_split (f : Coefficients) (m k a b : ℕ) (h : k < m) :
    specialize f m (m * a + k) b =
      (∑ i ∈ Finset.range a, f (m * a + k - m * i) i b) + f k a b := by
  have hm : 0 < m := Nat.zero_lt_of_lt h
  unfold specialize
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h, Nat.add_zero, Finset.sum_range_succ,
    Nat.add_sub_cancel_left]

/-- One matching sample per triple suffices. The sample may depend on all three
indices. Strong induction on a subtracts every contribution of smaller u-degree. -/
theorem eq_of_samples (f g : Coefficients)
    (samples : ∀ k a b : ℕ, ∃ m : ℕ, k < m ∧
      specialize f m (m * a + k) b = specialize g m (m * a + k) b) :
    ∀ k a b : ℕ, f k a b = g k a b := by
  intro k a b
  induction a using Nat.strong_induction_on generalizing k with
  | h a ih =>
    obtain ⟨m, hm, he⟩ := samples k a b
    rw [specialize_split f m k a b hm, specialize_split g m k a b hm] at he
    have lower : (∑ i ∈ Finset.range a, f (m * a + k - m * i) i b) =
        ∑ i ∈ Finset.range a, g (m * a + k - m * i) i b := by
      exact Finset.sum_congr rfl fun i hi => ih i (Finset.mem_range.mp hi) _
    rw [lower] at he
    exact add_left_cancel he

/-- The unbounded set of specializations can even vary with v-degree. -/
theorem duality_iff_specializations (n : ℕ) :
    Duality n ↔ ∀ b k : ℕ, ∃ m : ℕ, k < m ∧ ∀ N : ℕ,
      specialize (coeff n 1) m N b = specialize (coeff n 2) m N b := by
  constructor
  · intro h b k
    refine ⟨k + 1, Nat.lt_succ_self k, ?_⟩
    intro N
    exact Finset.sum_congr rfl fun i _ => h _ i b
  · intro h
    apply eq_of_samples
    intro k a b
    obtain ⟨m, hm, he⟩ := h b k
    exact ⟨m, hm, he _⟩

end SD3

namespace SD3

def convolve (f g : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N + 1), f i * g (N - i)

private theorem convolve_reflect (f g : ℕ → ℤ) (N : ℕ) :
    convolve f g N = ∑ i ∈ Finset.range (N + 1), f (N-i) * g i := by
  unfold convolve
  have hr := Finset.sum_range_reflect (fun i => f i * g (N-i)) (N+1)
  have hl : (∑ i ∈ Finset.range (N+1),
      f ((N+1)-1-i) * g (N-((N+1)-1-i))) =
      ∑ i ∈ Finset.range (N+1), f (N-i) * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i ≤ N := by simpa using Finset.mem_range.mp hi
    simp [Nat.sub_sub_self hiN]
  calc
    (∑ i ∈ Finset.range (N+1), f i * g (N-i)) =
        ∑ i ∈ Finset.range (N+1), f ((N+1)-1-i) * g (N-((N+1)-1-i)) := hr.symm
    _ = _ := hl

theorem convolve_cancel {f g h : ℕ → ℤ} (h0 : f 0 ≠ 0)
    (e : ∀ N, convolve f g N = convolve f h N) : g = h := by
  funext N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      have hconv := e N
      rw [convolve_reflect, convolve_reflect] at hconv
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hconv
      have hconv' :
          (∑ i ∈ Finset.range N, f (N-i) * g i) + f 0 * g N =
            (∑ i ∈ Finset.range N, f (N-i) * h i) + f 0 * h N := by
        simpa [Nat.sub_self] using hconv
      have hlower : (∑ i ∈ Finset.range N, f (N-i) * g i) =
          ∑ i ∈ Finset.range N, f (N-i) * h i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z => f (N-i) * z) (ih i (Finset.mem_range.mp hi))
      rw [hlower] at hconv'
      have hprod : f 0 * g N = f 0 * h N := add_left_cancel hconv'
      exact mul_left_cancel₀ h0 hprod

theorem convolve_comm (f g : ℕ → ℤ) (N : ℕ) :
    convolve f g N = convolve g f N := by
  rw [convolve_reflect]
  unfold convolve
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_comm _ _

end SD3

/-! Substituting v = q commutes with multiplication by a series in q. -/

namespace SD3

def diagonal (F : ℕ → ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ b ∈ Finset.range (N+1), F b (N-b)

private theorem triangle_pad (N i : ℕ) (hi : i ≤ N) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (N-i+1), f j =
      ∑ j ∈ Finset.range (N+1), if i+j ≤ N then f j else 0 := by
  have sub : Finset.range (N-i+1) ⊆ Finset.range (N+1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.sub_le _ _))
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    exact (if_pos (by omega)).symm
  · intro j _ hj
    rw [Finset.mem_range] at hj
    exact if_neg (by omega)

theorem diagonal_convolve (f : ℕ → ℤ) (F : ℕ → ℕ → ℤ) (N : ℕ) :
    convolve f (diagonal F) N = diagonal (fun b => convolve f (F b)) N := by
  have expand (G : ℕ → ℕ → ℤ) :
      (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N-i+1), G i j) =
      ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1),
        if i+j ≤ N then G i j else 0 :=
    Finset.sum_congr rfl fun i hi =>
      triangle_pad N i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (G i)
  unfold convolve diagonal
  simp_rw [Finset.mul_sum]
  rw [expand (fun i j => f i * F j (N-i-j)), expand (fun i j => f j * F i (N-i-j)),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm j i]

end SD3

namespace SD3.Fixed

abbrev Slot (n m : ℕ) := Label n × Fin m
abbrev Config (n m b : ℕ) := Slot n m → Bool × Fin (b+1)

instance configFintype (n m b : ℕ) : Fintype (Config n m b) :=
  @Pi.instFintype (Slot n m) (fun _ => Bool × Fin (b+1)) _ _ (fun _ => inferInstance)

variable {n m b : ℕ}

def bits (x : Config n m b) : ℕ := ∑ t, (x t).1.toNat
def vDeg (x : Config n m b) : ℕ := ∑ t, (x t).2.val
def qDeg (x : Config n m b) : ℕ :=
  ∑ t, t.2.val * ((x t).1.toNat + (x t).2.val)

def weight (c : ℤ) (x : Config n m b) : Weight n :=
  fun i => ∑ t, (((x t).1.toNat : ℤ) + (x t).2.val) * root c t.1 i

def term (c : ℤ) (N : ℕ) (x : Config n m b) : ℤ :=
  if qDeg x = N ∧ vDeg x = b ∧ weight c x = 0 then (-1 : ℤ) ^ bits x else 0

def coeff (n : ℕ) (c : ℤ) (m N b : ℕ) : ℤ :=
  ∑ x : Config n m b, term c N x

def Cancellation (n : ℕ) (c : ℤ) : Prop :=
  ∀ m N b : ℕ, 0 < m → specialize (SD3.coeff n c) m N b = coeff n c m N b

end SD3.Fixed

/-! After u = q^m each high level has two cancelling pairs. Index the pair
without v by false, the pair carrying v by true. Its total multiplicity
determines the torus weight and both remaining degrees. Only the bit of
the numerator affects the sign. -/

namespace SD3.Tail

def signedBit (d : ℕ) (e : Bool) : ℤ :=
  if e then (if d = 0 then 0 else -1) else 1

theorem sum_signedBit (d : ℕ) :
    (∑ e : Bool, signedBit d e) = if d = 0 then 1 else 0 := by
  cases d <;> simp [signedBit]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem sum_signedBits (d : ι → Fin (N+1)) :
    (∑ e : ι → Bool, ∏ i, signedBit (d i).val (e i)) = if d = 0 then 1 else 0 := by
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i e => signedBit (d i).val e)]
  simp only [sum_signedBit]
  split
  · next h => simp [h]
  · next h =>
      have h' : ∃ i, d i ≠ 0 := by
        by_contra! hz
        exact h (funext hz)
      obtain ⟨i, hi⟩ := h'
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg (fun hv => hi (Fin.ext hv))

/-- Sum out all numerator choices and all multiplicities for an arbitrary
remaining integer weight depending only on the multiplicities. -/
theorem contract (f : (ι → Fin (N+1)) → ℤ) :
    (∑ d : ι → Fin (N+1), ∑ e : ι → Bool,
       f d * ∏ i, signedBit (d i).val (e i)) = f 0 := by
  simp_rw [← Finset.mul_sum, sum_signedBits]
  simp

abbrev Index (n N : ℕ) := Site n N × Bool
abbrev Mass (n N : ℕ) := Index n N → Fin (N+1)

instance indexDecEq (n N : ℕ) : DecidableEq (Index n N) :=
  @instDecidableEqProd (Site n N) Bool inferInstance inferInstance

variable {n m b : ℕ}

def qDeg (m : ℕ) (d : Mass n N) : ℕ :=
  ∑ t, (m + t.1.2.val) * (d t).val

def vDeg (d : Mass n N) : ℕ :=
  ∑ t, if t.2 then (d t).val else 0

def weight (c : ℤ) (d : Mass n N) : Weight n :=
  fun i => ∑ t, ((d t).val : ℤ) * root c t.1.1 i

def contribution (c : ℤ) (x : Fixed.Config n m b) (d : Mass n N) : ℤ :=
  if Fixed.qDeg x + qDeg m d = N ∧ Fixed.vDeg x + vDeg d = b ∧
      Fixed.weight c x + weight c d = 0
  then (-1 : ℤ) ^ Fixed.bits x else 0

/-- Reorganized sum with unreduced tails. Reindexing the original sum into
this form is a separate proof obligation. -/
def packed (n : ℕ) (c : ℤ) (m N b : ℕ) : ℤ :=
  ∑ x : Fixed.Config n m b, ∑ d : Mass n N, ∑ e : Index n N → Bool,
    contribution c x d * ∏ i, signedBit (d i).val (e i)

theorem packed_eq_fixed (n : ℕ) (c : ℤ) (m N b : ℕ) :
    packed n c m N b = Fixed.coeff n c m N b := by
  unfold packed Fixed.coeff
  apply Finset.sum_congr rfl
  intro x _
  rw [contract (N := N) (contribution (N := N) c x)]
  have hw : weight c (0 : Mass n N) = 0 := by funext i; simp [weight]
  simp [contribution, Fixed.term, qDeg, vDeg, hw]

/-- The remaining reindexing must recover the original finite assignments
and their signs exactly, including zero padding at both cutoffs. -/
def Reindexing (n : ℕ) (c : ℤ) : Prop :=
  ∀ m N b : ℕ, 0 < m → specialize (SD3.coeff n c) m N b = packed n c m N b

theorem cancellation_of_reindexing (h : Reindexing n c) : Fixed.Cancellation n c := by
  intro m N b hm
  exact (h m N b hm).trans (packed_eq_fixed n c m N b)

end SD3.Tail

/-! Flatten the two finite sums before constructing the change of variables.
The u-degree belongs to the source point because it determines the q cutoff. -/

namespace SD3.Tail

abbrev Source (n m N b : ℕ) :=
  Σ a : Fin (N / m + 1), Assignment n (N - m * a.val) a.val b

abbrev Grouped (n m N b : ℕ) :=
  Fixed.Config n m b × Mass n N × (Index n N → Bool)

variable {n m N b : ℕ}

def original (c : ℤ) (x : Source n m N b) : ℤ := SD3.term c x.2

def grouped (c : ℤ) (y : Grouped n m N b) : ℤ :=
  contribution c y.1 y.2.1 * ∏ i, signedBit (y.2.1 i).val (y.2.2 i)

theorem sum_source (n : ℕ) (c : ℤ) (m N b : ℕ) :
    specialize (SD3.coeff n c) m N b = ∑ x : Source n m N b, original c x := by
  unfold specialize
  rw [Finset.sum_range, Fintype.sum_sigma]
  rfl

theorem sum_grouped (n : ℕ) (c : ℤ) (m N b : ℕ) :
    packed n c m N b = ∑ y : Grouped n m N b, grouped c y := by
  rw [Fintype.sum_prod_type]
  unfold packed
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  rfl

theorem source_degree (hm : 0 < m) (x : Source n m N b) :
    (N - m * x.1.val) + m * x.1.val = N := by
  apply Nat.sub_add_cancel
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ x.1.isLt)

end SD3.Tail

namespace SD3.Tail

variable {n k : ℕ} {M : Type} [AddCommMonoid M]

def pad (f : Site n k → M) (l : Label n) (j : ℕ) : M :=
  if h : j < k + 1 then f (l, ⟨j, h⟩) else 0

theorem sum_pad {N : ℕ} (f : Site n k → M) (h : k ≤ N) :
    (∑ t : Site n N, pad f t.1 t.2.val) = ∑ t, f t := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l hl
  change (∑ j : Fin (N + 1), pad f l j.val) =
    ∑ j : Fin (k + 1), f (l, j)
  have hpad : (∑ j : Fin (k + 1), pad f l j.val) =
      ∑ j : Fin (k + 1), f (l, j) := by
    apply Fintype.sum_congr
    intro j
    have hj : j.val < k + 1 := j.isLt
    simp [pad, hj]
  rw [← hpad]
  simp only [Fin.sum_univ_eq_sum_range]
  have hlen : N + 1 = (k + 1) + (N - k) := by omega
  rw [hlen, Finset.sum_range_add]
  have hsecond :
      (∑ j ∈ Finset.range (N - k), pad f l (k + 1 + j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [pad]
    split
    · omega
    · rfl
  rw [hsecond, add_zero]

theorem sum_split {n m N : ℕ} (f : Label n → ℕ → M) :
    (∑ t : SD3.Fixed.Slot n (m + (N + 1)), f t.1 t.2.val) =
      (∑ t : SD3.Fixed.Slot n m, f t.1 t.2.val) +
      (∑ t : Site n N, f t.1 (m + t.2.val)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  change (∑ j : Fin (m + (N + 1)), f l j.val) =
      (∑ j : Fin m, f l j.val) + (∑ j : Fin (N + 1), f l (m + j.val))
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f l (m + j))]
  rw [Finset.sum_range_add]

end SD3.Tail

namespace SD3.Tail

variable {ι : Type} [Fintype ι] {N : ℕ}

theorem signedBits_prod (d : ι → Fin (N + 1)) (e : ι → Bool) :
    (∏ i, signedBit (d i).val (e i)) =
      if ∀ i, (e i).toNat ≤ (d i).val then
        (-1 : ℤ) ^ (∑ i, (e i).toNat) else 0 := by
  classical
  by_cases hv : ∀ i, (e i).toNat ≤ (d i).val
  · have hfactor (i : ι) : signedBit (d i).val (e i) =
        (-1 : ℤ) ^ (e i).toNat := by
      cases hi : e i with
      | false => simp [signedBit]
      | true =>
          have hd : 0 < (d i).val := by
            have := hv i
            rw [hi] at this
            simpa using this
          simp [signedBit, Nat.ne_of_gt hd]
    simp only [if_pos hv]
    calc
      (∏ i, signedBit (d i).val (e i)) = ∏ i, (-1 : ℤ) ^ (e i).toNat := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfactor i
      _ = (-1 : ℤ) ^ ∑ i, (e i).toNat := by
        simpa using Finset.prod_pow_eq_pow_sum (s := Finset.univ)
          (f := fun i => (e i).toNat) (-1 : ℤ)
  · have hbad : ∃ i, ¬ (e i).toNat ≤ (d i).val := by
      by_contra hn
      apply hv
      intro i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hbad
    have he : e i = true := by
      cases h : e i <;> simp [h] at hi ⊢
    have hd : (d i).val = 0 := by
      rw [he] at hi
      have hno : ¬ 1 ≤ (d i).val := by simpa using hi
      have hlt : (d i).val < 1 := Nat.lt_of_not_ge hno
      omega
    have hz : signedBit (d i).val (e i) = 0 := by simp [signedBit, he, hd]
    rw [if_neg hv]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hz

theorem contribution_signedBits {n m b N : ℕ} (c : ℤ)
    (x : Fixed.Config n m b) (d : Mass n N) (e : Index n N → Bool) :
    contribution c x d * ∏ i, signedBit (d i).val (e i) =
      if (∀ i, (e i).toNat ≤ (d i).val) ∧
          Fixed.qDeg x + qDeg m d = N ∧ Fixed.vDeg x + vDeg d = b ∧
          Fixed.weight c x + weight c d = 0 then
        (-1 : ℤ) ^ (Fixed.bits x + ∑ i, (e i).toNat) else 0 := by
  rw [signedBits_prod]
  by_cases hv : ∀ i, (e i).toNat ≤ (d i).val
  · by_cases hc : Fixed.qDeg x + qDeg m d = N ∧
        Fixed.vDeg x + vDeg d = b ∧ Fixed.weight c x + weight c d = 0
    · simp [contribution, hv, hc, pow_add]
    · simp [contribution, hv, hc]
  · simp only [hv, false_and, if_false, mul_zero]

end SD3.Tail

/-! Group a source assignment into low sites and two pairs per high site.
The first pair is (ordinary numerator, u count), the second (mixed numerator,
v count). The second member of each pair is determined by the mass and bit. -/

namespace SD3.Tail

variable {n m k a b N : ℕ} {ω : Weight n}

def readChoice (x : Assignment n k a b) (l : Label n) (i : ℕ) : Choice a b :=
  if h : i < k+1 then x (l, ⟨i,h⟩) else (false,false,0,0)

@[simp] theorem readChoice_val (x : Assignment n k a b) (l : Label n) (i : Fin (k+1)) :
    readChoice x l i.val = x (l,i) := by simp [readChoice, i.isLt]

def AdmissibleAt (c : ℤ) (w : Weight n) (x : Source n m N b) : Prop :=
  qDegree x.2 = N - m*x.1.val ∧ uDegree x.2 = x.1.val ∧
    vDegree x.2 = b ∧ SD3.weight c x.2 = w

abbrev Admissible (c : ℤ) (x : Source n m N b) : Prop := AdmissibleAt c 0 x

def low (x : Source n m N b) : Fixed.Config n m b := fun t =>
  let r := readChoice x.2 t.1 t.2.val
  (r.1, r.2.2.2)

def pairAt (x : Source n m N b) (t : Index n N) : Bool × ℕ :=
  let early := readChoice x.2 t.1.1 t.1.2.val
  let late := readChoice x.2 t.1.1 (m + t.1.2.val)
  if t.2 then (early.2.1, late.2.2.2.val) else (late.1, early.2.2.1.val)

def total (x : Source n m N b) (t : Index n N) : ℕ :=
  (pairAt x t).1.toNat + (pairAt x t).2

theorem read_u_le (x : Assignment n k a b) (l : Label n) (i : ℕ) :
    Choice.uDeg (readChoice x l i) ≤ uDegree x := by
  unfold readChoice
  split
  · exact Finset.single_le_sum (f := fun t => Choice.uDeg (x t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  · exact Nat.zero_le _

theorem read_high_le (x : Assignment n k a b) (l : Label n) (i : ℕ) (hi : 0 < i) :
    Choice.height (readChoice x l i) ≤ qDegree x := by
  unfold readChoice
  split
  · next h =>
      have hsum : i * Choice.height (x (l, ⟨i,h⟩)) ≤ qDegree x :=
        Finset.single_le_sum (f := fun t => t.2.val * Choice.height (x t))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (l, ⟨i,h⟩))
      exact (Nat.le_mul_of_pos_left _ hi).trans hsum
  · exact Nat.zero_le _

theorem total_le {c : ℤ} (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x)
    (t : Index n N) : total x t ≤ N := by
  have hu := read_u_le x.2 t.1.1 t.1.2.val
  have hq := read_high_le x.2 t.1.1 (m + t.1.2.val) (by omega)
  rw [hx.2.1] at hu
  rw [hx.1] at hq
  have ha := Nat.le_mul_of_pos_left x.1.val hm
  have hN := source_degree hm x
  unfold Choice.uDeg at hu
  unfold Choice.height Choice.negCount at hq
  simp only [total, pairAt]
  split <;> simp only <;> omega

def forward {c : ℤ} (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    Grouped n m N b :=
  (low x, fun t => ⟨total x t, Nat.lt_succ_of_le (total_le hm x hx t)⟩,
   fun t => (pairAt x t).1)

theorem forward_valid {c : ℤ} (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x)
    (t : Index n N) :
    ((forward hm x hx).2.2 t).toNat ≤ ((forward hm x hx).2.1 t).val :=
  Nat.le_add_right _ _

end SD3.Tail

namespace SD3.Tail

variable {n k a b : ℕ} {M : Type} [AddCommMonoid M]

theorem sum_read {N : ℕ} (x : Assignment n k a b)
    (f : Label n → ℕ → Choice a b → M)
    (hz : ∀ l i, f l i (false, false, 0, 0) = 0) (hk : k ≤ N) :
    (∑ t : Site n N, f t.1 t.2.val (readChoice x t.1 t.2.val)) =
      ∑ t : Site n k, f t.1 t.2.val (x t) := by
  let g : Site n k → M := fun t => f t.1 t.2.val (x t)
  have heq : (∑ t : Site n N, f t.1 t.2.val (readChoice x t.1 t.2.val)) =
      ∑ t : Site n N, pad g t.1 t.2.val := by
    apply Fintype.sum_congr
    intro t
    by_cases h : t.2.val < k + 1
    · simp [pad, g, readChoice, h]
    · simp [pad, readChoice, h, hz]
  rw [heq, sum_pad g hk]

theorem sum_read_split {m N : ℕ} (x : Assignment n k a b)
    (f : Label n → ℕ → Choice a b → M)
    (hz : ∀ l i, f l i (false, false, 0, 0) = 0) (hk : k ≤ N) :
    (∑ t : Fixed.Slot n m, f t.1 t.2.val (readChoice x t.1 t.2.val)) +
      (∑ t : Site n N,
        f t.1 (m + t.2.val) (readChoice x t.1 (m + t.2.val))) =
      ∑ t : Site n k, f t.1 t.2.val (x t) := by
  let g : Label n → ℕ → M := fun l i => f l i (readChoice x l i)
  have hs := sum_split g (n := n) (m := m) (N := N)
  have hr := sum_read (x := x) (f := f) hz (show k ≤ m + N by omega)
  rw [← hr]
  simpa [g] using hs.symm

end SD3.Tail

namespace SD3.Tail

theorem forward_pair_bits {n m N b : ℕ} (x : Source n m N b) :
    (∑ t : Index n N, (pairAt x t).1.toNat) =
      (∑ t : Site n N, (readChoice x.2 t.1 (m + t.2.val)).1.toNat) +
      (∑ t : Site n N, (readChoice x.2 t.1 t.2.val).2.1.toNat) := by
  rw [Fintype.sum_prod_type]
  simp [pairAt, Finset.sum_add_distrib]
  exact Nat.add_comm _ _

theorem pair_vDeg {n m N b : ℕ} (x : Source n m N b) (d : Mass n N)
    (hd : ∀ t, (d t).val = total x t) :
    vDeg d =
      (∑ t : Site n N, (readChoice x.2 t.1 t.2.val).2.1.toNat) +
      (∑ t : Site n N, (readChoice x.2 t.1 (m + t.2.val)).2.2.2.val) := by
  unfold vDeg
  rw [Fintype.sum_prod_type]
  simp [hd, total, pairAt, Finset.sum_add_distrib]

end SD3.Tail

/-! Applying the two padding identities to the low and shifted components
preserves the sign exponent exactly, as well as the v-degree. -/

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem forward_bits (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    Fixed.bits (forward hm x hx).1 +
        (∑ i, ((forward hm x hx).2.2 i).toNat) =
      ∑ t, Choice.negCount (x.2 t) := by
  have h₀ := sum_read_split (m := m) (N := N) x.2
    (fun _ _ y => y.1.toNat) (fun _ _ => rfl) (Nat.sub_le _ _)
  have h₁ := sum_read (N := N) x.2
    (fun _ _ y => y.2.1.toNat) (fun _ _ => rfl) (Nat.sub_le _ _)
  change Fixed.bits (low x) + (∑ i, (pairAt x i).1.toNat) = _
  rw [forward_pair_bits, ← Nat.add_assoc]
  simp only [Fixed.bits, low, Choice.negCount, Finset.sum_add_distrib]
  rw [h₀, h₁]

theorem group_v (x : Source n m N b) (d : Mass n N)
    (hd : ∀ t, (d t).val = total x t) :
    Fixed.vDeg (low x) + vDeg d = SD3.vDegree x.2 := by
  have h₀ := sum_read_split (m := m) (N := N) x.2
    (fun _ _ y => y.2.2.2.val) (fun _ _ => rfl) (Nat.sub_le _ _)
  have h₁ := sum_read (N := N) x.2
    (fun _ _ y => y.2.1.toNat) (fun _ _ => rfl) (Nat.sub_le _ _)
  rw [pair_vDeg x d hd, Nat.add_comm (∑ t : Site n N, (readChoice x.2 t.1 t.2.val).2.1.toNat),
    ← Nat.add_assoc]
  simp only [Fixed.vDeg, low, vDegree, Choice.vDeg, Finset.sum_add_distrib]
  rw [h₀, h₁]

theorem forward_v (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    Fixed.vDeg (forward hm x hx).1 + vDeg (forward hm x hx).2.1 = b := by
  exact (group_v x (forward hm x hx).2.1 (fun _ => rfl)).trans hx.2.2.1

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

def ValidAt (c : ℤ) (w : Weight n) (y : Grouped n m N b) : Prop :=
  (∀ t, (y.2.2 t).toNat ≤ (y.2.1 t).val) ∧
  Fixed.qDeg y.1 + qDeg m y.2.1 = N ∧ Fixed.vDeg y.1 + vDeg y.2.1 = b ∧
  Fixed.weight c y.1 + weight c y.2.1 = w

abbrev Valid (c : ℤ) (y : Grouped n m N b) : Prop := ValidAt c 0 y

def remaining (y : Grouped n m N b) (t : Index n N) : ℕ :=
  (y.2.1 t).val - (y.2.2 t).toNat

def recoveredU (y : Grouped n m N b) : ℕ :=
  ∑ t : Site n N, (remaining y (t, false) + (y.2.2 (t, true)).toNat)

theorem recoveredU_forward (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    recoveredU (forward hm x hx) = x.1.val := by
  refine Eq.trans ?_ hx.2.1
  have h := sum_read (N := N) x.2 (fun _ _ z => Choice.uDeg z)
    (fun _ _ => rfl) (Nat.sub_le _ _)
  simpa [recoveredU, remaining, forward, total, pairAt, Choice.uDeg, uDegree] using h

theorem recoveredU_bound (y : Grouped n m N b) (hy : ValidAt c ω y) :
    m * recoveredU y ≤ N := by
  have hs : m * recoveredU y ≤ qDeg m y.2.1 := by
    unfold recoveredU qDeg
    rw [Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro t _
    rw [Fintype.sum_bool]
    change m * _ ≤ (m + t.2.val) * (y.2.1 (t,true)).val +
      (m + t.2.val) * (y.2.1 (t,false)).val
    rw [← Nat.mul_add]
    have hb := hy.1 (t,true)
    apply Nat.mul_le_mul (Nat.le_add_right _ _)
    unfold remaining
    omega
  have hN := hy.2.1
  omega

def recoveredA (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y) :
    Fin (N / m + 1) :=
  ⟨recoveredU y, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr
    (by rw [Nat.mul_comm]; exact recoveredU_bound y hy))⟩

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem group_q (x : Source n m N b) (d : Mass n N)
    (hd : ∀ t, (d t).val = total x t) :
    Fixed.qDeg (low x) + qDeg m d = SD3.qDegree x.2 + m * SD3.uDegree x.2 := by
  let f₁ : Label n → ℕ → Choice (x.1.val) b → ℕ :=
    fun _ _ y => y.1.toNat + y.2.2.2.val
  let f₂ : Label n → ℕ → Choice (x.1.val) b → ℕ :=
    fun _ _ y => y.2.1.toNat + y.2.2.1.val
  have hlow := sum_read_split (m := m) (N := N) (x := x.2)
    (fun l i y => i * f₁ l i y)
    (by intro l i; simp [f₁]) (Nat.sub_le _ _)
  have hhigh := sum_read (N := N) (x := x.2)
    (fun l i y => (m + i) * f₂ l i y)
    (by intro l i; simp [f₂]) (by omega)
  have hmass : qDeg m d =
      ∑ t : Site n N, (m + t.2.val) *
        (f₁ t.1 (m + t.2.val) (readChoice x.2 t.1 (m + t.2.val)) +
         f₂ t.1 t.2.val (readChoice x.2 t.1 t.2.val)) := by
    unfold qDeg
    rw [Fintype.sum_prod_type]
    simp [hd, total, pairAt, f₁, f₂, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  have hlowq : Fixed.qDeg (low x) =
      ∑ t : Fixed.Slot n m, t.2.val * f₁ t.1 t.2.val
        (readChoice x.2 t.1 t.2.val) := rfl
  rw [hlowq, hmass]
  conv_lhs =>
    rhs
    arg 2
    ext t
    rw [Nat.mul_add]
  rw [Finset.sum_add_distrib, ← Nat.add_assoc, hlow, hhigh]
  unfold SD3.qDegree SD3.uDegree
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro t
  simp only [f₁, f₂, Choice.height, Choice.negCount, Choice.uDeg]
  ring

theorem forward_q (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    Fixed.qDeg (forward hm x hx).1 + qDeg m (forward hm x hx).2.1 = N := by
  rw [show (forward hm x hx).1 = low x from rfl, group_q x (forward hm x hx).2.1 (fun _ => rfl), hx.1, hx.2.1]
  exact source_degree hm x

end SD3.Tail

namespace SD3.Tail

variable {n m N a b : ℕ} {c : ℤ} {ω : Weight n}

private def ordinaryPart (c : ℤ) (i : Fin n) (l : Label n) (_ : ℕ) (y : Choice a b) : ℤ :=
  ((y.1.toNat : ℤ) + y.2.2.2.val) * root c l i

private def mixedPart (c : ℤ) (i : Fin n) (l : Label n) (_ : ℕ) (y : Choice a b) : ℤ :=
  ((y.2.1.toNat : ℤ) + y.2.2.1.val) * root c l i

private theorem pair_weight (i : Fin n) (x : Source n m N b) (t : Site n N) :
    (∑ e : Bool, (total x (t,e) : ℤ) * root c t.1 i) =
      ordinaryPart c i t.1 (m+t.2.val) (readChoice x.2 t.1 (m+t.2.val)) +
      mixedPart c i t.1 t.2.val (readChoice x.2 t.1 t.2.val) := by
  rw [Fintype.sum_bool, ← add_mul]
  unfold ordinaryPart mixedPart
  rw [← add_mul]
  congr 1
  simp only [total, pairAt, Bool.false_eq_true, if_false, if_true, Nat.cast_add]
  ac_rfl

theorem group_weight (x : Source n m N b) (d : Mass n N)
    (hd : ∀ t, (d t).val = total x t) :
    Fixed.weight c (low x) + weight c d = SD3.weight c x.2 := by
  funext i
  simp only [Pi.add_apply, weight, hd]
  have ho := sum_read_split (m := m) (N := N) x.2 (ordinaryPart c i)
    (by intros; simp [ordinaryPart]) (Nat.sub_le _ _)
  have hu := sum_read (N := N) x.2 (mixedPart c i)
    (by intros; simp [mixedPart]) (Nat.sub_le _ _)
  change (∑ t : Fixed.Slot n m, ordinaryPart c i t.1 t.2.val
    (readChoice x.2 t.1 t.2.val)) +
    (∑ t : Index n N, (total x t : ℤ) * root c t.1.1 i) = _
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp_rw [pair_weight, Finset.sum_add_distrib]
  rw [← add_assoc, ho, hu, ← Finset.sum_add_distrib]
  unfold SD3.weight
  apply Finset.sum_congr rfl
  intro t _
  unfold ordinaryPart mixedPart
  rw [← add_mul]
  congr 1
  simp only [Choice.height, Choice.negCount, Nat.cast_add]
  ac_rfl

theorem forward_weight (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    Fixed.weight c (forward hm x hx).1 + weight c (forward hm x hx).2.1 = ω := by
  exact (group_weight (c := c) x (forward hm x hx).2.1 (fun _ => rfl)).trans hx.2.2.2

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem valid_forward (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    ValidAt c ω (forward hm x hx) :=
  ⟨forward_valid hm x hx, forward_q hm x hx, forward_v hm x hx, forward_weight hm x hx⟩

theorem forward_term (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c 0 x) :
    grouped c (forward hm x hx) = original c x := by
  have hv := valid_forward hm x hx
  have ha := hx
  unfold ValidAt at hv
  unfold AdmissibleAt at ha
  unfold grouped original term sign
  rw [contribution_signedBits, if_pos hv, if_pos ha, forward_bits]

end SD3.Tail

/-! Decode the four fields at every original level before restricting to k.
At level j the mixed bit and u count come from tail j, whereas the ordinary
bit and v count come from the low region or tail j-m. -/

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

def early (y : Grouped n m N b) (l : Label n) (j : ℕ) : Bool × ℕ :=
  if h : j < N + 1 then
    let t : Site n N := (l, ⟨j,h⟩)
    (y.2.2 (t,true), remaining y (t,false))
  else (false,0)

def late (y : Grouped n m N b) (l : Label n) (j : ℕ) : Bool × ℕ :=
  if h : j < m then
    let t : Fixed.Slot n m := (l, ⟨j,h⟩)
    ((y.1 t).1, (y.1 t).2.val)
  else if h' : j - m < N + 1 then
    let t : Site n N := (l, ⟨j-m,h'⟩)
    (y.2.2 (t,false), remaining y (t,true))
  else (false,0)

theorem early_at (y : Grouped n m N b) (t : Site n N) :
    early y t.1 t.2.val = (y.2.2 (t,true), remaining y (t,false)) := by
  simp only [early, dif_pos t.2.isLt]

theorem late_low (y : Grouped n m N b) (t : Fixed.Slot n m) :
    late y t.1 t.2.val = ((y.1 t).1, (y.1 t).2.val) := by
  simp [late, t.2.isLt]

theorem late_high (y : Grouped n m N b) (t : Site n N) :
    late y t.1 (m + t.2.val) = (y.2.2 (t,false), remaining y (t,true)) := by
  simp only [late, dif_neg (Nat.not_lt_of_ge (Nat.le_add_right m t.2.val)),
    Nat.add_sub_cancel_left, dif_pos t.2.isLt]

theorem early_bound (y : Grouped n m N b) (l : Label n) (j : ℕ) :
    (early y l j).2 ≤ recoveredU y := by
  unfold early
  split
  · next h =>
      let t : Site n N := (l, ⟨j,h⟩)
      exact (Nat.le_add_right _ _).trans
        (Finset.single_le_sum (f := fun t => remaining y (t,false) + (y.2.2 (t,true)).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  · exact Nat.zero_le _

theorem late_bound (y : Grouped n m N b) (hy : ValidAt c ω y) (l : Label n) (j : ℕ) :
    (late y l j).2 ≤ b := by
  unfold late
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · split
    · next h =>
        let t : Index n N := ((l, ⟨j-m,h⟩),true)
        have hle : (y.2.1 t).val ≤ vDeg y.2.1 :=
          Finset.single_le_sum (f := fun i : Index n N => if i.2 then (y.2.1 i).val else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        change remaining y t ≤ b
        have hb := hy.2.2.1
        unfold remaining
        omega
    · exact Nat.zero_le _

def decode (y : Grouped n m N b) (hy : ValidAt c ω y) (l : Label n) (j : ℕ) :
    Choice (recoveredU y) b :=
  ((late y l j).1, (early y l j).1,
   ⟨(early y l j).2, Nat.lt_succ_of_le (early_bound y l j)⟩,
   ⟨(late y l j).2, Nat.lt_succ_of_le (late_bound y hy l j)⟩)

def backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y) :
    Source n m N b :=
  ⟨recoveredA hm y hy, fun t => decode y hy t.1 t.2.val⟩

end SD3.Tail

namespace SD3.Tail

theorem early_forward {n m N b : ℕ} {c : ℤ} {ω : Weight n} (hm : 0 < m)
    (x : Source n m N b) (hx : AdmissibleAt c ω x) (l : Label n) (j : ℕ) (hj : j ≤ N) :
    early (forward hm x hx) l j =
      ((readChoice x.2 l j).2.1, (readChoice x.2 l j).2.2.1.val) := by
  let t : Site n N := (l, ⟨j, Nat.lt_succ_of_le hj⟩)
  simpa [forward, remaining, total, pairAt, t] using early_at (forward hm x hx) t

theorem late_forward {n m N b : ℕ} {c : ℤ} {ω : Weight n} (hm : 0 < m)
    (x : Source n m N b) (hx : AdmissibleAt c ω x) (l : Label n) (j : ℕ) (hj : j ≤ N) :
    late (forward hm x hx) l j =
      ((readChoice x.2 l j).1, (readChoice x.2 l j).2.2.2.val) := by
  by_cases h : j < m
  · let t : Fixed.Slot n m := (l, ⟨j, h⟩)
    simpa [forward, low, t, readChoice] using
      (late_low (forward hm x hx) t)
  · have hjm : m + (j - m) = j := by omega
    let t : Site n N := (l, ⟨j - m, by omega⟩)
    simpa [forward, remaining, total, pairAt, t, hjm] using
      (late_high (forward hm x hx) t)

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

/- The exponent a determines both finite types in an assignment.
Compare unbounded field values before identifying those types. -/
private def fields {a : ℕ} (r : Choice a b) : (Bool × ℕ) × (Bool × ℕ) :=
  ((r.2.1, r.2.2.1.val), (r.1, r.2.2.2.val))

private theorem source_ext (x z : Source n m N b) (ha : x.1.val = z.1.val)
    (h : ∀ l j, j ≤ N → fields (readChoice x.2 l j) = fields (readChoice z.2 l j)) :
    x = z := by
  obtain ⟨a,x⟩ := x
  obtain ⟨a',z⟩ := z
  have : a = a' := Fin.ext ha
  subst a'
  congr 1
  funext ⟨l,j⟩
  have he := h l j.val ((Nat.le_of_lt_succ j.isLt).trans (Nat.sub_le _ _))
  simp only [readChoice_val, fields, Prod.mk.injEq] at he
  exact Prod.ext he.2.1 (Prod.ext he.1.1 (Prod.ext (Fin.ext he.1.2) (Fin.ext he.2.2)))

theorem backward_forward (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x) :
    backward hm (forward hm x hx) (valid_forward hm x hx) = x := by
  have ha := recoveredU_forward hm x hx
  apply source_ext _ _ ha
  intro l j hj
  by_cases hk : j < N - m * x.1.val + 1
  · have hk' : j < N - m * (recoveredA hm (forward hm x hx)
        (valid_forward hm x hx)).val + 1 := by
      change j < N - m * recoveredU (forward hm x hx) + 1
      rwa [ha]
    simp only [backward, readChoice, dif_pos hk']
    change (early (forward hm x hx) l j, late (forward hm x hx) l j) =
      fields (readChoice x.2 l j)
    rw [early_forward hm x hx l j hj, late_forward hm x hx l j hj]
    rfl
  · simp [backward, readChoice, recoveredA, ha, hk, fields]

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem low_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y)
    (hr : ∀ (l : Label n) (j : ℕ),
      readChoice (backward hm y hy).2 l j = decode y hy l j) :
    low (backward hm y hy) = y.1 := by
  funext t
  rcases t with ⟨l, j⟩
  have hlate' : late y l j.val = ((y.1 (l, j)).1, (y.1 (l, j)).2.val) :=
    late_low y (l, j)
  simp only [low]
  change ((readChoice (backward hm y hy).2 l j.val).1,
    (readChoice (backward hm y hy).2 l j.val).2.2.2) = y.1 (l, j)
  rw [hr l j.val]
  simp only [decode]
  apply Prod.ext
  · change (late y l j.val).1 = (y.1 (l, j)).1
    exact congrArg Prod.fst hlate'
  · apply Fin.ext
    change (late y l j.val).2 = (y.1 (l, j)).2.val
    exact congrArg Prod.snd hlate'

theorem bits_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y)
    (hr : ∀ (l : Label n) (j : ℕ),
      readChoice (backward hm y hy).2 l j = decode y hy l j)
    (t : Index n N) : (pairAt (backward hm y hy) t).1 = y.2.2 t := by
  rcases t with ⟨⟨l, j⟩, e⟩
  let t : Site n N := (l, j)
  have hearly := early_at y t
  have hlate := late_high y t
  have hread₀ := hr l j.val
  have hread₁ := hr l (m + j.val)
  cases e <;> simp [pairAt, hread₀, hread₁, decode, hearly, hlate, t]

theorem total_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y)
    (hr : ∀ (l : Label n) (j : ℕ),
      readChoice (backward hm y hy).2 l j = decode y hy l j)
    (t : Index n N) : total (backward hm y hy) t = (y.2.1 t).val := by
  rcases t with ⟨⟨l, j⟩, e⟩
  let s : Site n N := (l, j)
  have hearly := early_at y s
  have hlate := late_high y s
  have hread₀ := hr l j.val
  have hread₁ := hr l (m + j.val)
  cases e
  · have hv := hy.1 ((l, j), false)
    simp [total, pairAt, hread₀, hread₁, decode, hearly, hlate, remaining, s]
    omega
  · have hv := hy.1 ((l, j), true)
    simp [total, pairAt, hread₀, hread₁, decode, hearly, hlate, remaining, s]
    omega

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem inverse_energy (y : Grouped n m N b) (hy : ValidAt c ω y) :
    Fixed.qDeg y.1 +
      (∑ t : Site n N,
        (t.2.val * (remaining y (t,false) + (y.2.2 (t,true)).toNat) +
          (m + t.2.val) * (remaining y (t,true) + (y.2.2 (t,false)).toNat))) +
      m * recoveredU y = N := by
  have hcount (t : Site n N) :
      remaining y (t,false) + (y.2.2 (t,true)).toNat +
        (remaining y (t,true) + (y.2.2 (t,false)).toNat) =
      (y.2.1 (t,false)).val + (y.2.1 (t,true)).val := by
    have h₀ := hy.1 (t,false)
    have h₁ := hy.1 (t,true)
    unfold remaining
    omega
  have henergy :
      (∑ t : Site n N,
        (t.2.val * (remaining y (t,false) + (y.2.2 (t,true)).toNat) +
          (m + t.2.val) * (remaining y (t,true) + (y.2.2 (t,false)).toNat))) +
      m * recoveredU y = qDeg m y.2.1 := by
    unfold recoveredU qDeg
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    have hc := hcount t
    calc
      _ = (m + t.2.val) *
          (remaining y (t,false) + (y.2.2 (t,true)).toNat +
            (remaining y (t,true) + (y.2.2 (t,false)).toNat)) := by ring
      _ = (m + t.2.val) * ((y.2.1 (t,false)).val + (y.2.1 (t,true)).val) := by rw [hc]
      _ = (m + (t,true).1.2.val) * (y.2.1 (t,true)).val +
          (m + (t,false).1.2.val) * (y.2.1 (t,false)).val := by simp; ring
  rw [Nat.add_assoc, henergy, hy.2.1]

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

private theorem zero_pair {j k : ℕ} (hj : k < j) (e : Bool) (a : ℕ)
    (h : j * (a + e.toNat) ≤ k) : (e,a) = (false,0) := by
  have hz : a + e.toNat = 0 := by
    by_contra hn
    exact (Nat.not_le_of_lt hj) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans h)
  cases e <;> simp_all

private theorem energy_le (y : Grouped n m N b) (hy : ValidAt c ω y) (t : Site n N) :
    t.2.val * (remaining y (t,false) + (y.2.2 (t,true)).toNat) +
      (m + t.2.val) * (remaining y (t,true) + (y.2.2 (t,false)).toNat) ≤
        N - m * recoveredU y := by
  have hs := Finset.single_le_sum (f := fun s : Site n N =>
    s.2.val * (remaining y (s,false) + (y.2.2 (s,true)).toNat) +
      (m + s.2.val) * (remaining y (s,true) + (y.2.2 (s,false)).toNat))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  have he := inverse_energy y hy
  dsimp only at hs
  omega

theorem early_zero_above (y : Grouped n m N b) (hy : ValidAt c ω y)
    (l : Label n) (j : ℕ) (hj : N - m * recoveredU y < j) :
    early y l j = (false, 0) := by
  unfold early
  split
  · next h =>
      exact zero_pair hj _ _ ((Nat.le_add_right _ _).trans (energy_le y hy (l, ⟨j,h⟩)))
  · rfl

theorem late_zero_above (y : Grouped n m N b) (hy : ValidAt c ω y)
    (l : Label n) (j : ℕ) (hj : N - m * recoveredU y < j) :
    late y l j = (false, 0) := by
  by_cases h : j < m
  · let t : Fixed.Slot n m := (l, ⟨j,h⟩)
    have hs : j * ((y.1 t).1.toNat + (y.1 t).2.val) ≤ Fixed.qDeg y.1 :=
      Finset.single_le_sum (f := fun i : Fixed.Slot n m =>
        i.2.val * ((y.1 i).1.toNat + (y.1 i).2.val))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have he := inverse_energy y hy
    refine (late_low y t).trans (zero_pair hj _ _ ?_)
    rw [Nat.add_comm (y.1 t).2.val]
    omega
  · by_cases h' : j - m < N + 1
    · let t : Site n N := (l, ⟨j-m,h'⟩)
      have e : j = m + t.2.val := (Nat.add_sub_of_le (Nat.le_of_not_gt h)).symm
      rw [e] at hj ⊢
      exact (late_high y t).trans (zero_pair hj _ _
        ((Nat.le_add_left _ _).trans (energy_le y hy t)))
    · simp [late, h, h']

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

/- A criterion for the reverse map. No admissibility proof is needed to
compare the low data, flags and natural-valued totals of a source point. -/
theorem admissible_of_group (x : Source n m N b) (y : Grouped n m N b) (hy : ValidAt c ω y)
    (ha : x.1.val = recoveredU y) (hl : low x = y.1)
    (hf : ∀ t, (pairAt x t).1 = y.2.2 t)
    (hd : ∀ t, total x t = (y.2.1 t).val) : AdmissibleAt c ω x := by
  have hu : uDegree x.2 = x.1.val := by
    refine Eq.trans ?_ ha.symm
    have h := sum_read (N := N) x.2 (fun _ _ z => Choice.uDeg z)
      (fun _ _ => rfl) (Nat.sub_le _ _)
    unfold recoveredU remaining
    simp_rw [← hd, ← hf]
    simpa [total, pairAt, Choice.uDeg, uDegree] using h.symm
  have hmass := fun t => (hd t).symm
  have hq := group_q x y.2.1 hmass
  have hv := group_v x y.2.1 hmass
  have hw := group_weight (c := c) x y.2.1 hmass
  rw [hl, hy.2.1, hu] at hq
  rw [hl, hy.2.2.1] at hv
  rw [hl, hy.2.2.2] at hw
  exact ⟨by omega, hu, hv.symm, hw.symm⟩

theorem forward_of_group (hm : 0 < m) (x : Source n m N b) (hx : AdmissibleAt c ω x)
    (y : Grouped n m N b) (hl : low x = y.1)
    (hf : ∀ t, (pairAt x t).1 = y.2.2 t)
    (hd : ∀ t, total x t = (y.2.1 t).val) : forward hm x hx = y :=
  Prod.ext hl (Prod.ext (funext fun t => Fin.ext (hd t)) (funext hf))

end SD3.Tail

namespace SD3.Tail

variable {n m N b : ℕ} {c : ℤ} {ω : Weight n}

theorem read_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y)
    (l : Label n) (j : ℕ) :
    readChoice (backward hm y hy).2 l j = decode y hy l j := by
  by_cases hj : j < N - m * recoveredU y + 1
  · simp [backward, readChoice, recoveredA, hj]
  · have h : N - m * recoveredU y < j := by omega
    simp [backward, readChoice, recoveredA, hj, decode, early_zero_above y hy l j h,
      late_zero_above y hy l j h]

theorem admissible_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y) :
    AdmissibleAt c ω (backward hm y hy) := by
  have hr := read_backward hm y hy
  exact admissible_of_group _ y hy rfl (low_backward hm y hy hr)
    (bits_backward hm y hy hr) (total_backward hm y hy hr)

theorem forward_backward (hm : 0 < m) (y : Grouped n m N b) (hy : ValidAt c ω y) :
    forward hm (backward hm y hy) (admissible_backward hm y hy) = y := by
  have hr := read_backward hm y hy
  exact forward_of_group hm _ _ y (low_backward hm y hy hr)
    (bits_backward hm y hy hr) (total_backward hm y hy hr)

end SD3.Tail

namespace SD3
namespace Tail

def regroupAt {n m N b : ℕ} (c : ℤ) (ω : Weight n) (hm : 0 < m) :
    {x : Source n m N b // AdmissibleAt c ω x} ≃ {y : Grouped n m N b // ValidAt c ω y} where
  toFun x := ⟨forward hm x.val x.property, valid_forward hm x.val x.property⟩
  invFun y := ⟨backward hm y.val y.property, admissible_backward hm y.val y.property⟩
  left_inv x := Subtype.ext (backward_forward hm x.val x.property)
  right_inv y := Subtype.ext (forward_backward hm y.val y.property)

def regroup {n m N b : ℕ} (c : ℤ) (hm : 0 < m) :
    {x : Source n m N b // Admissible c x} ≃ {y : Grouped n m N b // Valid c y} :=
  regroupAt c 0 hm

theorem restrict_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℤ) (h : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i = ∑ i : {i // p i}, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ => h i.val i.property)

theorem reindexing (n : ℕ) (c : ℤ) : Reindexing n c := by
  classical
  intro m N b hm
  rw [sum_source, sum_grouped]
  rw [restrict_sum (Admissible c) (original c) (by
    intro x h
    unfold original term
    exact if_neg h)]
  rw [restrict_sum (Valid c) (grouped c) (by
    intro y h
    unfold grouped
    rw [contribution_signedBits]
    exact if_neg h)]
  exact Fintype.sum_equiv (regroup c hm) _ _ fun x => (forward_term hm x.val x.property).symm

end Tail

theorem Fixed.cancellation (n : ℕ) (c : ℤ) : Fixed.Cancellation n c :=
  Tail.cancellation_of_reindexing (Tail.reindexing n c)

end SD3

namespace SD3.Fixed

theorem qDeg_le (x : Config n m b) :
    qDeg x ≤ (∑ t : Slot n m, t.2.val) + (m - 1) * vDeg x := by
  unfold qDeg vDeg
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [Nat.mul_add]
  have hb : (x t).1.toNat ≤ 1 := by cases (x t).1 <;> decide
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left t.2.val hb)
    (Nat.mul_le_mul_right _ (by omega))

theorem coeff_eq_zero_of_gt (c : ℤ) (N : ℕ) (xBound : ℕ)
    (hN : xBound < N) (hbound : ∀ x : Config n m b, vDeg x = b → qDeg x ≤ xBound) :
    coeff n c m N b = 0 := by
  unfold coeff
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hq : qDeg x = N
  · by_cases hv : vDeg x = b
    · have hqbound := hbound x hv
      omega
    · simp [term, hq, hv]
  · simp [term, hq]

theorem coeff_eq_zero_above_bound (c : ℤ) (N : ℕ)
    (hN : (∑ t : Slot n m, t.2.val) + (m - 1) * b < N) :
    coeff n c m N b = 0 := by
  apply coeff_eq_zero_of_gt c N _ hN
  intro x hv
  simpa [hv] using qDeg_le x

end SD3.Fixed
