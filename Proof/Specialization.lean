import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Proof.Weyl

namespace BCMacdonald.Kernel.Formal
open PowerSeries
noncomputable section

abbrev RatQV := PowerSeries (PowerSeries ℚ)
abbrev rationalQ := PowerSeries.map (Int.castRingHom ℚ)
abbrev rationalQV := PowerSeries.map rationalQ

def mass (A : QV) : PowerSeries ℚ := rationalQ (constantCoeff A)

def average (A : QV) : RatQV := C (mass A)⁻¹ * rationalQV A

theorem rationalQV_injective : Function.Injective rationalQV :=
  PowerSeries.map_injective _ (PowerSeries.map_injective _ (Int.cast_injective (α := ℚ)))

theorem mass_value (n c m : ℕ) (hc : c = 1 ∨ c = 2) (hm : 0 < m) :
    constantCoeff (mass (ct (letterLift n c m))) = (2 : ℚ)^n * Nat.factorial n := by
  rw [mass, ct_letters, map_mul, constant_ct_common, one_mul,
    ← coeff_zero_eq_constantCoeff_apply, rationalQ, coeff_map,
    ← coeff_zero_eq_constantCoeff_apply, coeff_ct_root]
  change ((level n c m 0 0 : ℤ) : ℚ) = _
  rw [level_zero n c m hm, Weyl.base_value n hc]
  simp

theorem mass_ne_zero (n c m : ℕ) (hc : c = 1 ∨ c = 2) (hm : 0 < m) :
    constantCoeff (mass (ct (letterLift n c m))) ≠ 0 := by
  rw [mass_value n c m hc hm]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _))

theorem clear_average {A : QV} (h : constantCoeff (mass A) ≠ 0) :
    C (mass A) * average A = rationalQV A := by
  rw [average, ← mul_assoc, ← map_mul, PowerSeries.mul_inv_cancel _ h, map_one, one_mul]

theorem cross_iff_average {A B : QV}
    (hA : constantCoeff (mass A) ≠ 0) (hB : constantCoeff (mass B) ≠ 0) :
    Cross A B ↔ average A = average B := by
  have unit (D : QV) (h : constantCoeff (mass D) ≠ 0) : IsUnit (C (mass D) : RatQV) :=
    (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map C
  unfold Cross
  rw [← rationalQV_injective.eq_iff, map_mul, map_mul]
  simp only [rationalQV, PowerSeries.map_C]
  change C (mass A) * rationalQV B = C (mass B) * rationalQV A ↔ _
  rw [← clear_average hB, ← clear_average hA, mul_left_comm (C (mass B)) (C (mass A)),
    (unit A hA).mul_right_inj, (unit B hB).mul_right_inj, eq_comm]

/-- At each positive level these two functions are the normalized
averages of the strict and weak letter products of equation (3). -/
def avgB (n m : ℕ) := average (ct (letterLift n 1 m))
def avgC (n m : ℕ) := average (ct (letterLift n 2 m))

theorem duality_iff_averages (n : ℕ) :
    SD3.Duality n ↔ ∀ m : ℕ, 0 < m → avgB n m = avgC n m := by
  rw [Weyl.duality_iff_letterAverages, letterAverages_iff_normalized]
  unfold Normalized
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  rw [← cross_roots_iff, ← cross_letters_iff]
  exact cross_iff_average (mass_ne_zero n 1 m (.inl rfl) hm)
    (mass_ne_zero n 2 m (.inr rfl) hm)

end
end BCMacdonald.Kernel.Formal

namespace SD3

private theorem pad_j (N m i : ℕ) (hm : 0 < m) (hi : i ≤ N) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range ((N - i) / m + 1), f j) =
      ∑ j ∈ Finset.range (N / m + 1), if i + m * j ≤ N then f j else 0 := by
  have hsub : Finset.range ((N - i) / m + 1) ⊆ Finset.range (N / m + 1) := by
    apply Finset.range_mono
    apply Nat.succ_le_succ
    exact Nat.div_le_div_right (Nat.sub_le N i)
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    have hjrange : j < (N - i) / m + 1 := Finset.mem_range.mp hj
    have hj' : j ≤ (N - i) / m := by omega
    have hmj' : j * m ≤ N - i := (Nat.le_div_iff_mul_le hm).mp hj'
    have hmj : m * j ≤ N - i := by simpa [Nat.mul_comm] using hmj'
    have hguard : i + m * j ≤ N := by omega
    exact (if_pos hguard).symm
  · intro j hj hnot
    have hj' : ¬ j ≤ (N - i) / m := by
      intro h
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have hmj' : ¬ j * m ≤ N - i := by
      intro h
      exact hj' ((Nat.le_div_iff_mul_le hm).mpr h)
    have hmj : ¬ m * j ≤ N - i := by simpa [Nat.mul_comm] using hmj'
    have hguard : ¬ i + m * j ≤ N := by omega
    exact if_neg hguard

private theorem pad_i (N k : ℕ) (hk : k ≤ N) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (N - k + 1), f i) =
      ∑ i ∈ Finset.range (N + 1), if i + k ≤ N then f i else 0 := by
  have sub : Finset.range (N - k + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.sub_le _ _))
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact (if_pos (by omega)).symm
  · intro i _ hi
    rw [Finset.mem_range] at hi
    exact if_neg (by omega)

theorem triangle_swap (m N : ℕ) (hm : 0 < m) (F : ℕ → ℕ → ℤ) :
    (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range ((N - i) / m + 1), F i j) =
      ∑ j ∈ Finset.range (N / m + 1), ∑ i ∈ Finset.range (N - m * j + 1), F i j := by
  have expandLeft :
      (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range ((N - i) / m + 1), F i j) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N / m + 1),
          if i + m * j ≤ N then F i j else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact pad_j N m i hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (F i)
  have expandRight :
      (∑ j ∈ Finset.range (N / m + 1), ∑ i ∈ Finset.range (N - m * j + 1), F i j) =
        ∑ j ∈ Finset.range (N / m + 1), ∑ i ∈ Finset.range (N + 1),
          if i + m * j ≤ N then F i j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjrange : j < N / m + 1 := Finset.mem_range.mp hj
    have hj' : j ≤ N / m := by omega
    have hmj' : j * m ≤ N := (Nat.le_div_iff_mul_le hm).mp hj'
    have hmj : m * j ≤ N := by simpa [Nat.mul_comm] using hmj'
    exact pad_i N (m * j) hmj (fun i => F i j)
  rw [expandLeft, expandRight, Finset.sum_comm]

end SD3

/-! Specialization respects the product of a series independent of v
and a three-variable series. The identity only uses finite sums. -/

namespace SD3

theorem convolve_specialize (f : ℕ → ℤ) (g : Coefficients) (m N b : ℕ) (hm : 0 < m) :
    convolve f (fun k => specialize g m k b) N =
      ∑ j ∈ Finset.range (N/m+1), convolve f (fun k => g k j b) (N-m*j) := by
  unfold convolve specialize
  simp_rw [Finset.mul_sum]
  rw [triangle_swap m N hm (fun i j => f i * g (N-i-m*j) j b)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.sub_sub, Nat.add_comm i, ← Nat.sub_sub]

private theorem regroup_triangle (n : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ a ∈ Finset.range (n+1), ∑ j ∈ Finset.range (a+1), F j (a-j)) =
      ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n-j+1), F j k := by
  rw [← Finset.sum_range_reflect (fun a => ∑ j ∈ Finset.range (a+1), F j (a-j)) (n+1)]
  have hs := triangle_swap 1 n (by decide) (fun i j => F j (n-i-j))
  simp only [Nat.div_one, one_mul] at hs
  simp only [Nat.add_sub_cancel]
  rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  have h := Finset.sum_range_reflect (F j) (n-j+1)
  simpa only [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm j] using h

private theorem div_tail (m N j : ℕ) (hm : 0 < m) (hj : j ≤ N/m) :
    (N-m*j)/m = N/m-j := by
  have hj' := (Nat.le_div_iff_mul_le hm).mp hj
  rw [Nat.mul_comm m j]
  apply Nat.le_antisymm
  · have hs := Nat.div_mul_le_self (N-j*m) m
    apply (Nat.le_sub_iff_add_le hj).mpr
    rw [Nat.le_div_iff_mul_le hm, Nat.add_mul]
    omega
  · have hs := Nat.div_mul_le_self N m
    rw [Nat.le_div_iff_mul_le hm, Nat.sub_mul]
    omega

def cross (f g : Coefficients) : Coefficients := fun k a b =>
  ∑ j ∈ Finset.range (a+1), convolve (fun i => f i j 0) (fun i => g i (a-j) b) k

theorem specialize_cross (f g : Coefficients) (m N b : ℕ) (hm : 0 < m) :
    specialize (cross f g) m N b =
      convolve (fun k => specialize f m k 0) (fun k => specialize g m k b) N := by
  rw [convolve_comm, convolve_specialize _ _ m N 0 hm]
  let F := fun j l => convolve (fun i => f i j 0) (fun i => g i l b) (N-m*(j+l))
  refine Eq.trans ?_ ((regroup_triangle (N/m) F).trans ?_)
  · unfold specialize cross
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j hj
    unfold F
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [convolve_comm, convolve_specialize _ _ m _ b hm,
      div_tail m N j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    apply Finset.sum_congr rfl
    intro l _
    unfold F
    rw [Nat.mul_add, Nat.sub_sub]

end SD3

namespace BCMacdonald.Kernel.Formal
open PowerSeries
noncomputable section

def Samples (n : ℕ) : Prop :=
  ∀ b k : ℕ, ∃ m : ℕ, k < m ∧ coeff b (avgB n m) = coeff b (avgC n m)

theorem clear_coeff {A B : QV} (hA : constantCoeff (mass A) ≠ 0)
    (hB : constantCoeff (mass B) ≠ 0) {b : ℕ}
    (h : coeff b (average A) = coeff b (average B)) :
    coeff b (C (constantCoeff A) * B) = coeff b (C (constantCoeff B) * A) := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [← coeff_map, ← coeff_map]
  change coeff b (rationalQV _) = coeff b (rationalQV _)
  simp only [map_mul rationalQV]
  simp only [rationalQV, PowerSeries.map_C]
  change coeff b (C (mass A) * rationalQV B) = coeff b (C (mass B) * rationalQV A)
  rw [← clear_average hB, ← clear_average hA, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, h, mul_left_comm]

theorem cancel_degree {A B D : QV} (hd : constantCoeff D = 1) (b : ℕ)
    (h : coeff b (D*A) = coeff b (D*B))
    (lower : ∀ i, i < b → coeff i A = coeff i B) :
    coeff b A = coeff b B := by
  have e : coeff b (D*(A-B)) = 0 := by rw [mul_sub, map_sub, h, sub_self]
  rw [coeff_mul, Finset.sum_eq_single (0,b)] at e
  · simpa only [coeff_zero_eq_constantCoeff_apply D, hd, one_mul, map_sub, sub_eq_zero] using e
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hj : j < b := by
      change i+j = b at hij
      simp only [ne_eq, Prod.mk.injEq] at hne
      omega
    change coeff i D * coeff j (A-B) = 0
    rw [map_sub, lower j hj, sub_self, mul_zero]
  · simp

def productAt (n m : ℕ) (c d : ℤ) : QV :=
  C (constantCoeff (ct (rootLift n c m))) * ct (rootLift n d m)

theorem productAt_coeff (n m : ℕ) (c d : ℤ) (b N : ℕ) (hm : 0 < m) :
    coeff N (coeff b (productAt n m c d)) =
      SD3.specialize (SD3.cross (raw n c) (raw n d)) m N b := by
  rw [productAt, coeff_cross, SD3.specialize_cross _ _ _ _ _ hm]
  simp only [coeff_ct_root, raw, SD3.Fixed.cancellation n c m _ _ hm,
    SD3.Fixed.cancellation n d m _ _ hm]

theorem sample_product {n m b : ℕ} (hm : 0 < m)
    (h : coeff b (avgB n m) = coeff b (avgC n m))
    (lower : ∀ i, i < b → coeff i (productAt n m 1 2) = coeff i (productAt n m 2 1)) :
    coeff b (productAt n m 1 2) = coeff b (productAt n m 2 1) := by
  apply cancel_degree (constant_ct_common n m) b _ lower
  have e := clear_coeff (mass_ne_zero n 1 m (.inl rfl) hm)
    (mass_ne_zero n 2 m (.inr rfl) hm) h
  simp only [ct_letters, map_mul constantCoeff, constant_ct_common, one_mul] at e
  rw [mul_left_comm _ (ct (commonLift n m)), mul_left_comm (C _) (ct (commonLift n m))] at e
  exact e

/-- At fixed degree, interpolate the cross product and hence recover
all levels at that degree, including the ones skipped by the samples. -/
theorem products_all {n : ℕ} (h : Samples n) (b m : ℕ) (hm : 0 < m) :
    coeff b (productAt n m 1 2) = coeff b (productAt n m 2 1) := by
  induction b using Nat.strong_induction_on generalizing m with
  | h b ih =>
    let f : SD3.Coefficients := fun k a _ => SD3.cross (raw n 1) (raw n 2) k a b
    let g : SD3.Coefficients := fun k a _ => SD3.cross (raw n 2) (raw n 1) k a b
    have eq : ∀ k a j, f k a j = g k a j := by
      apply SD3.eq_of_samples
      intro k a j
      obtain ⟨l, hl, hs⟩ := h b k
      have hp := Nat.zero_lt_of_lt hl
      have e := sample_product hp hs (fun i hi => ih i hi l hp)
      refine ⟨l, hl, ?_⟩
      have es := congrArg (coeff (l*a+k)) e
      rw [productAt_coeff _ _ _ _ _ _ hp, productAt_coeff _ _ _ _ _ _ hp] at es
      simpa only [f, g, SD3.specialize] using es
    apply PowerSeries.ext
    intro N
    rw [productAt_coeff _ _ _ _ _ _ hm, productAt_coeff _ _ _ _ _ _ hm]
    unfold SD3.specialize
    apply Finset.sum_congr rfl
    intro i _
    exact eq (N-m*i) i b

theorem duality_iff_samples (n : ℕ) : SD3.Duality n ↔ Samples n := by
  constructor
  · intro h b k
    exact ⟨k+1, Nat.lt_succ_self k, congrArg (coeff b)
      ((duality_iff_averages n).mp h _ (Nat.succ_pos k))⟩
  · intro h
    rw [Weyl.duality_iff_letterAverages, letterAverages_iff_normalized]
    intro m hm
    apply (cross_roots_iff n m).mp
    exact PowerSeries.ext fun b => products_all h b m hm

end
end BCMacdonald.Kernel.Formal

/-! For fixed rank and flavor degree, any finite list of nonzero
denominators over ℚ[√q,√t] can be excluded. A specialization sends
√t to (√q)^m. The outer polynomial has only finitely many roots in
ℚ[√q], whereas these proposed roots have distinct degrees. -/
namespace BCMacdonald.Generic
open Kernel.Formal Polynomial
noncomputable section

def bound (p : R) : ℕ := p.roots.toFinset.sup natDegree

theorem eval_ne_zero {p : R} (hp : p ≠ 0) {m : ℕ} (hm : bound p < m) :
    p.eval (X^m) ≠ 0 := by
  intro e
  have hr : X^m ∈ p.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e)
  have he : natDegree (X^m : ℚ[X]) ≤ bound p :=
    Finset.le_sup (f := natDegree) hr
  rw [natDegree_X_pow] at he
  exact hm.not_ge he

theorem good_level (s : Finset R) (hs : ∀ p ∈ s, p ≠ 0) (k : ℕ) :
    ∃ m : ℕ, k < m ∧ ∀ p ∈ s, p.eval (X^m) ≠ 0 := by
  let m := max k (s.sup bound) + 1
  have hm := Nat.lt_succ_self (max k (s.sup bound))
  refine ⟨m, lt_of_le_of_lt (le_max_left ..) hm, ?_⟩
  intro p hp
  apply eval_ne_zero (hs p hp)
  exact lt_of_le_of_lt ((Finset.le_sup (f := bound) hp).trans (le_max_right ..)) hm

/-- Only the denominators at one rank and one v-degree need to be
controlled simultaneously. This does not assume that a map on the
entire fraction field exists at a specialized level. -/
theorem duality_of_good_levels (n : ℕ)
    (h : ∀ b : ℕ, ∃ s : Finset R, (∀ p ∈ s, p ≠ 0) ∧
      ∀ m : ℕ, 0 < m → (∀ p ∈ s, p.eval (X^m) ≠ 0) →
        PowerSeries.coeff b (avgB n m) = PowerSeries.coeff b (avgC n m)) :
    SD3.Duality n := by
  apply (duality_iff_samples n).mpr
  intro b k
  obtain ⟨s, hs, he⟩ := h b
  obtain ⟨m, hm, ok⟩ := good_level s hs k
  exact ⟨m, hm, he m (Nat.zero_lt_of_lt hm) ok⟩

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic

noncomputable section

abbrev Half := FractionRing (PowerSeries ℚ)

abbrev inclSeries : PowerSeries ℚ →+* Half := algebraMap _ _

abbrev inclPoly : Polynomial ℚ →+* Half :=
  inclSeries.comp Polynomial.coeToPowerSeries.ringHom

abbrev evenSeries : PowerSeries ℚ →+* Half :=
  inclSeries.comp (PowerSeries.expand 2 (by decide)).toRingHom

theorem inclPoly_injective : Function.Injective inclPoly := by
  apply (IsFractionRing.injective (PowerSeries ℚ) (Half)).comp
  exact Polynomial.coe_injective ℚ

theorem evenSeries_injective : Function.Injective evenSeries := by
  apply (IsFractionRing.injective (PowerSeries ℚ) (Half)).comp
  intro f g h
  have hexp : (PowerSeries.expand 2 (by decide)).toRingHom f =
      (PowerSeries.expand 2 (by decide)).toRingHom g := h
  apply PowerSeries.ext
  intro n
  have hn := congrArg (PowerSeries.coeff (2 * n)) hexp
  change PowerSeries.coeff (2 * n) (PowerSeries.expand 2 (by decide) f) =
    PowerSeries.coeff (2 * n) (PowerSeries.expand 2 (by decide) g) at hn
  simpa only [PowerSeries.coeff_expand_mul] using hn

theorem evenSeries_X : evenSeries PowerSeries.X = inclPoly Polynomial.X ^ 2 := by
  simp [evenSeries, inclPoly, inclSeries, PowerSeries.expand_X,
    Polynomial.coeToPowerSeries.ringHom]

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
noncomputable section
variable {F : Type*} [Field F] {φ : R →+* F} {f g : K} {a b : F}

def ValueAt (φ : R →+* F) (f : K) (a : F) : Prop :=
  ∃ p d : R, φ d ≠ 0 ∧ f * embed d = embed p ∧ a * φ d = φ p

theorem ValueAt.clear (h : ValueAt φ f a) {p d : R} (e : f * embed d = embed p) :
    a * φ d = φ p := by
  obtain ⟨u,v,hv,ef,ea⟩ := h
  have he : u * d = p * v := by
    apply embed_injective
    rw [map_mul, map_mul, ← ef, ← e, mul_right_comm]
  apply mul_right_cancel₀ hv
  rw [mul_right_comm, ea, ← map_mul, he, map_mul]

theorem ValueAt.unique (h : ValueAt φ f a) (k : ValueAt φ f b) : a = b := by
  obtain ⟨_,_,hd,ef,eb⟩ := k
  exact mul_right_cancel₀ hd ((h.clear ef).trans eb.symm)

theorem value_embed (φ : R →+* F) (p : R) : ValueAt φ (embed p) (φ p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem value_zero (φ : R →+* F) : ValueAt φ 0 0 := by
  simpa using value_embed φ 0

theorem value_one (φ : R →+* F) : ValueAt φ 1 1 := by
  simpa using value_embed φ 1

theorem ValueAt.add (h : ValueAt φ f a) (k : ValueAt φ g b) :
    ValueAt φ (f+g) (a+b) := by
  obtain ⟨u,v,hv,ef,ea⟩ := h
  obtain ⟨p,d,hd,eg,eb⟩ := k
  refine ⟨u*d+p*v, v*d, by rw [map_mul]; exact mul_ne_zero hv hd, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← ef, ← eg, add_mul, ← mul_assoc,
      ← mul_assoc, mul_right_comm g]
  · rw [map_add, map_mul, map_mul, map_mul, ← ea, ← eb, add_mul, ← mul_assoc,
      ← mul_assoc, mul_right_comm b]

theorem ValueAt.mul (h : ValueAt φ f a) (k : ValueAt φ g b) :
    ValueAt φ (f*g) (a*b) := by
  obtain ⟨u,v,hv,ef,ea⟩ := h
  obtain ⟨p,d,hd,eg,eb⟩ := k
  refine ⟨u*p, v*d, by rw [map_mul]; exact mul_ne_zero hv hd, ?_, ?_⟩
  · rw [map_mul, map_mul, ← ef, ← eg, mul_mul_mul_comm]
  · rw [map_mul, map_mul, ← ea, ← eb, mul_mul_mul_comm]

theorem ValueAt.sub (h : ValueAt φ f a) (k : ValueAt φ g b) :
    ValueAt φ (f-g) (a-b) := by
  have minus : ValueAt φ (-1) (-1) := by simpa using value_embed φ (-1)
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (minus.mul k)

theorem ValueAt.inv (h : ValueAt φ f a) (ha : a ≠ 0) : ValueAt φ f⁻¹ a⁻¹ := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact ha (h.unique (value_zero φ))
  obtain ⟨p,d,hd,ef,ea⟩ := h
  exact ⟨d,p,by rw [← ea]; exact mul_ne_zero ha hd,
    by rw [← ef, inv_mul_cancel_left₀ hf], by rw [← ea, inv_mul_cancel_left₀ ha]⟩

theorem ValueAt.div (h : ValueAt φ f a) (k : ValueAt φ g b) (hb : b ≠ 0) :
    ValueAt φ (f/g) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hb)

theorem ValueAt.pow (h : ValueAt φ f a) (i : ℕ) : ValueAt φ (f^i) (a^i) := by
  induction i with
  | zero => simpa using value_one φ
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem value_sum {ι : Type*} (s : Finset ι) (u : ι → K) (z : ι → F)
    (h : ∀ i ∈ s, ValueAt φ (u i) (z i)) :
    ValueAt φ (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_zero φ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Polynomial
noncomputable section

def atLevel (m : ℕ) : R →+* Half :=
  inclPoly.comp (evalRingHom (X^m))

theorem atLevel_apply (m : ℕ) (p : R) : atLevel m p = inclPoly (p.eval (X^m)) := rfl

theorem atLevel_ne_zero (m : ℕ) {p : R} (h : p.eval (X^m) ≠ 0) : atLevel m p ≠ 0 :=
  fun hz => h (inclPoly_injective (hz.trans (map_zero inclPoly).symm))

theorem value_q (m : ℕ) : ValueAt (atLevel m) q (evenSeries PowerSeries.X) := by
  rw [evenSeries_X]
  apply ValueAt.pow
  simpa only [atLevel_apply, eval_C] using value_embed (atLevel m) (C X)

theorem value_t (m : ℕ) : ValueAt (atLevel m) t (evenSeries PowerSeries.X ^ m) := by
  rw [evenSeries_X, ← pow_mul, Nat.mul_comm, pow_mul]
  apply ValueAt.pow
  simpa only [atLevel_apply, eval_X, map_pow] using value_embed (atLevel m) X

theorem value_eventually (f : K) :
    ∃ d : R, d ≠ 0 ∧ ∀ m : ℕ, d.eval (X^m) ≠ 0 → ∃ z, ValueAt (atLevel m) f z := by
  obtain ⟨p,d,hd,rfl⟩ := IsFractionRing.div_surjective (A := R) f
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  intro m hm
  exact ⟨_, (value_embed (atLevel m) p).div (value_embed _ d) (atLevel_ne_zero m hm)⟩

end
end BCMacdonald.Generic

namespace BCMacdonald

theorem count_split (lam : ℕ → ℕ) (b : ℕ) :
    (∑ i ∈ Finset.range (2*b), lam i) = topCount lam b + bottomCount lam b := by
  induction b with
  | zero => simp [topCount, bottomCount]
  | succ b ih =>
      have hn : 2 * (b + 1) = 2 * b + 1 + 1 := by omega
      rw [hn, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [topCount, bottomCount, Finset.sum_range_succ]
      unfold topCount bottomCount at ih
      rw [ih]
      omega

end BCMacdonald

namespace BCMacdonald.Generic

open PowerSeries

theorem even_X_ne : evenSeries PowerSeries.X ≠ 0 := by
  intro h
  have h' : evenSeries PowerSeries.X = evenSeries 0 := by rw [map_zero]; exact h
  have hx : PowerSeries.X = 0 := evenSeries_injective h'
  exact PowerSeries.X_ne_zero hx

theorem even_X_pow_injective : Function.Injective (fun k : ℕ => evenSeries PowerSeries.X ^ k) := by
  intro k l h
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ (2*k) = Polynomial.X ^ (2*l) := by
    apply inclPoly_injective
    calc
      inclPoly ((Polynomial.X : Polynomial ℚ) ^ (2*k)) = inclPoly Polynomial.X ^ (2*k) := by simp
      _ = (inclPoly Polynomial.X ^ 2)^k := by rw [pow_mul]
      _ = evenSeries PowerSeries.X ^ k := by rw [evenSeries_X]
      _ = evenSeries PowerSeries.X ^ l := h
      _ = (inclPoly Polynomial.X ^ 2)^l := by rw [evenSeries_X]
      _ = inclPoly Polynomial.X ^ (2*l) := by rw [pow_mul]
      _ = inclPoly ((Polynomial.X : Polynomial ℚ) ^ (2*l)) := by simp
  have hd := congrArg Polynomial.natDegree hpoly
  have heq : 2*k = 2*l := by simpa only [Polynomial.natDegree_X_pow] using hd
  omega

end BCMacdonald.Generic

namespace BCMacdonald.Generic
noncomputable section
variable {b n m i j : ℕ}

abbrev qSeries := evenSeries PowerSeries.X

end
end BCMacdonald.Generic

namespace BCMacdonald.Quadratic
noncomputable section

open Generic Kernel.Formal

theorem qSeries_units : Kernel.UnitsAt qSeries := by
  intro r hr he
  have e : qSeries^0 = qSeries^r := by rw [pow_zero]; exact sub_eq_zero.mp he
  exact (Nat.ne_of_lt hr) (even_X_pow_injective e)

end
end BCMacdonald.Quadratic

namespace BCMacdonald.Quadratic
open Generic Kernel.Formal PowerSeries
noncomputable section

abbrev liftQ : PowerSeries ℤ →+* Half := evenSeries.comp rationalQ

theorem liftQ_injective : Function.Injective liftQ :=
  evenSeries_injective.comp (PowerSeries.map_injective _ (Int.cast_injective (α := ℚ)))

theorem liftQ_X : liftQ X = qSeries := by
  simp [liftQ, rationalQ, qSeries]

theorem liftQ_mass (A : QV) (hA : constantCoeff (mass A) ≠ 0) :
    liftQ (constantCoeff A) ≠ 0 := by
  intro hz
  have he : mass A = 0 := evenSeries_injective (hz.trans (map_zero evenSeries).symm)
  exact hA (by rw [he, map_zero])

variable {n m : ℕ}

end
end BCMacdonald.Quadratic
