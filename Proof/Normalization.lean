import Proof.Cancellation
import Proof.Flavor

/-! Section 1. This generalizes SD3.DoubleSum and SD3.Normalization.
For every positive m the substitution t = q^m is locally finite.
SD3.duality_iff_specializations recovers all independent coefficients.
The common nonzero Weyl constant remains an explicit hypothesis. -/

namespace BCMacdonald

open SD3

def level (n : ℕ) (c : ℤ) (m b N : ℕ) : ℤ := Fixed.coeff n c m N b

def Normalized (n : ℕ) : Prop := ∀ m : ℕ, 0 < m → ∀ b N,
  convolve (level n 1 m 0) (level n 2 m b) N =
    convolve (level n 2 m 0) (level n 1 m b) N

def doubleFixed (n : ℕ) (c : ℤ) (m l K : ℕ) : ℤ :=
  ∑ b ∈ Finset.range (K / l + 1), Fixed.coeff n c m (K - l * b) b

private theorem doubleFixed_rect (n : ℕ) (c : ℤ) (m l K : ℕ)
    (hm : 0 < m) (hl : 0 < l) :
    doubleFixed n c m l K =
      ∑ b ∈ Finset.range (K / l + 1),
        ∑ a ∈ Finset.range (K / m + 1),
          if m * a + l * b ≤ K then
            coeff n c (K - (m * a + l * b)) a b else 0 := by
  classical
  unfold doubleFixed
  apply Finset.sum_congr rfl
  intro b hb
  have hlb : l * b ≤ K := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hl).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
  rw [← Fixed.cancellation n c m (K - l * b) b hm]
  unfold specialize
  have guard (a : ℕ) : a ∈ Finset.range ((K - l*b) / m + 1) ↔ m*a + l*b ≤ K := by
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm, Nat.mul_comm a]
    omega
  have hsub : Finset.range ((K - l*b) / m + 1) ⊆ Finset.range (K / m + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _)))
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · apply Finset.sum_congr rfl
    intro a ha
    rw [if_pos ((guard a).mp ha), Nat.sub_sub, Nat.add_comm (l*b)]
  · intro a _ ha
    exact if_neg (mt (guard a).mpr ha)

private theorem doubleFixed_swap (n : ℕ) (c : ℤ) (m l K : ℕ)
    (hm : 0 < m) (hl : 0 < l) :
    doubleFixed n c m l K = doubleFixed n c l m K := by
  classical
  rw [doubleFixed_rect n c m l K hm hl, doubleFixed_rect n c l m K hl hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Nat.add_comm (m*a), coeff_swap n c _ a b]

theorem level_zero (n : ℕ) (c : ℤ) (m : ℕ) (hm : 0 < m) :
    level n c m 0 0 = level n c 1 0 0 := by
  unfold level
  rw [← Fixed.cancellation n c m 0 0 hm,
    ← Fixed.cancellation n c 1 0 0 (by decide)]
  simp [specialize]

private theorem level_one_zero (n : ℕ) (c : ℤ) (N : ℕ) (hn : 0 < N) :
    level n c 1 0 N = 0 := by
  apply Fixed.coeff_eq_zero_above_bound
  simpa [level] using hn

private theorem level_one (n : ℕ) (h : Normalized n)
    (he : level n 1 1 0 0 = level n 2 1 0 0)
    (hne : level n 1 1 0 0 ≠ 0) (b : ℕ) :
    level n 1 1 b = level n 2 1 b := by
  have hz : level n 1 1 0 = level n 2 1 0 := by
    funext N
    cases N with
    | zero => exact he
    | succ k => rw [level_one_zero n 1 _ (Nat.succ_pos k),
        level_one_zero n 2 _ (Nat.succ_pos k)]
  apply convolve_cancel hne
  intro N
  have hc := h 1 (by decide) b N
  rw [← hz] at hc
  exact hc.symm

private theorem diagonal_swap (n : ℕ) (c : ℤ) (m : ℕ) (hm : 0 < m) (N : ℕ) :
    diagonal (level n c m) N = doubleFixed n c 1 m N := by
  rw [← doubleFixed_swap n c m 1 N hm (by decide)]
  simp [doubleFixed, diagonal, level]

private theorem all_levels (n : ℕ) (he : level n 1 1 0 0 = level n 2 1 0 0)
    (hne : level n 1 1 0 0 ≠ 0) (h : Normalized n) :
    ∀ m N b : ℕ, 0 < m → level n 1 m b N = level n 2 m b N := by
  intro m N b hm
  have hd : diagonal (level n 1 m) = diagonal (level n 2 m) := by
    funext K
    rw [diagonal_swap n 1 m hm K, diagonal_swap n 2 m hm K]
    exact Finset.sum_congr rfl fun j _ => congrFun (level_one n h he hne j) _
  have hz : level n 1 m 0 0 ≠ 0 := by
    rwa [level_zero n 1 m hm]
  have h0 : diagonal (level n 1 m) 0 ≠ 0 := by
    simpa [diagonal] using hz
  have hbase : level n 1 m 0 = level n 2 m 0 := by
    apply convolve_cancel h0
    intro K
    rw [convolve_comm, convolve_comm (diagonal (level n 1 m)) (level n 2 m 0)]
    conv_lhs => rw [hd]
    rw [diagonal_convolve, diagonal_convolve]
    exact Finset.sum_congr rfl fun j _ => h m hm j _
  have hall : level n 1 m b = level n 2 m b := by
    apply convolve_cancel hz
    intro K
    have hc := h m hm b K
    rw [← hbase] at hc
    exact hc.symm
  exact congrFun hall N

theorem duality_of_normalized (n : ℕ)
    (he : level n 1 1 0 0 = level n 2 1 0 0)
    (hne : level n 1 1 0 0 ≠ 0) (h : Normalized n) : SD3.Duality n := by
  rw [SD3.duality_iff_specializations n]
  intro b k
  refine ⟨k + 1, Nat.lt_succ_self k, ?_⟩
  intro N
  rw [Fixed.cancellation n 1 (k+1) N b (by omega),
    Fixed.cancellation n 2 (k+1) N b (by omega)]
  exact all_levels n he hne h (k+1) N b (by omega)

theorem normalized_of_duality (n : ℕ) (h : SD3.Duality n) : Normalized n := by
  intro m hm b N
  have eq : level n 1 m = level n 2 m := by
    funext a k
    unfold level
    rw [← Fixed.cancellation n 1 m k a hm, ← Fixed.cancellation n 2 m k a hm]
    exact Finset.sum_congr rfl fun i _ => h _ i a
  rw [eq]

end BCMacdonald
