import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Proof.FiniteRows

/-! The exact sign in the Vandermonde clearing in (6). -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {κ R : Type*} [LinearOrder κ] [CommRing R]

def deltaOn (s : Finset κ) (y : κ → R) : R :=
  ∏ i ∈ s, ∏ j ∈ s, if i < j then y i-y j else 1

def earlier (s : Finset κ) (i : κ) : ℕ := (s.filter (· < i)).card

theorem deltaOn_erase (s : Finset κ) (y : κ → R) {i : κ} (hi : i ∈ s) :
    deltaOn s y = (-1 : R)^earlier s i * deltaOn (s.erase i) y *
      ∏ j ∈ s.erase i, (y i-y j) := by
  let a := fun k j => if k < j then y k-y j else 1
  change (∏ k ∈ s, ∏ j ∈ s, a k j) = _
  rw [← mul_prod_erase s _ hi, ← mul_prod_erase s (a i) hi,
    show a i i = 1 from if_neg (lt_irrefl _), one_mul]
  have h : (∏ k ∈ s.erase i, ∏ j ∈ s, a k j) =
      (∏ k ∈ s.erase i, a k i) * deltaOn (s.erase i) y := by
    rw [deltaOn, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    exact (mul_prod_erase s (a k) hi).symm
  have he : (∏ j ∈ s.erase i, a i j) * (∏ j ∈ s.erase i, a j i) =
      (-1 : R)^earlier s i * ∏ j ∈ s.erase i, (y i-y j) := by
    have hh : (-1 : R)^earlier s i = ∏ j ∈ s.erase i, (if j < i then (-1 : R) else 1) := by
      have hh' : (s.erase i).filter (· < i) = s.filter (· < i) := by
        ext j
        simp only [mem_filter, mem_erase]
        constructor
        · exact fun h => ⟨h.1.2,h.2⟩
        · exact fun h => ⟨⟨h.2.ne,h.1⟩,h.2⟩
      rw [← prod_filter, prod_const, hh']
      rfl
    rw [hh, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hj | hj
    · simp [a, hj, hj.not_gt]
    · simp [a, hj, hj.not_gt]
  rw [h, ← mul_assoc, he]
  ring

variable {F : Type*} [Field F] [Fintype κ]

theorem deltaOn_mul_elemRow (y : κ → F) (hy : Function.Injective y)
    (q t : F) (e r : ℕ) (ks : List ℕ) :
    deltaOn univ y * elemRow y q t e r ks =
      ∑ i, (-1:F)^earlier univ i * deltaOn (univ.erase i) y *
        (elemProduct (univ.erase i) y ks * pivotNumer (univ.erase i) y (y i) q t e r) := by
  rw [elemRow, finiteRow, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hd : pairDen y i ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hy h.symm)
  rw [deltaOn_erase univ y (mem_univ i), mul_assoc]
  congr 1
  exact mul_div_cancel₀ _ hd

end
end BCMacdonald.Ward

/-! The numerator in (6) as an actual multivariate polynomial, evaluated
at distinct points. This step does not use a polynomial divisibility assertion. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {κ F : Type*} [Field F]

def numerPoly (s : Finset κ) (i : κ) (q t : F) (e r : ℕ) : MvPolynomial κ F :=
  ∑ d ∈ range (s.card+1), C ((-t)^d) * elemOn s X d *
    (signPoly q t e r (s.card-d)).eval₂ C (X i)

theorem eval_elemOn (s : Finset κ) (y : κ → F) (d : ℕ) :
    eval y (elemOn s X d) = elemOn s y d := by
  simp only [elemOn, map_sum, map_prod, eval_X]

theorem eval_numerPoly (s : Finset κ) (i : κ) (q t : F) (e r : ℕ) (y : κ → F) :
    eval y (numerPoly s i q t e r) = pivotNumer s y (y i) q t e r := by
  simp only [numerPoly, pivotNumer, map_sum, map_mul, eval_C, eval_elemOn,
    Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, map_pow, eval_X]

theorem eval_elemProduct (s : Finset κ) (y : κ → F) (ks : List ℕ) :
    eval y (elemProduct s X ks) = elemProduct s y ks := by
  induction ks with
  | nil => simp [elemProduct]
  | cons k ks ih =>
    change eval y (elemOn s X k * elemProduct s X ks) = _
    rw [map_mul, eval_elemOn, ih]
    rfl

variable [LinearOrder κ]

theorem eval_deltaOn (s : Finset κ) (y : κ → F) :
    eval y (deltaOn s X) = deltaOn s y := by
  simp only [deltaOn, map_prod, apply_ite (eval y), map_one, map_sub, eval_X]

variable [Fintype κ]

def clearedRow (κ : Type*) [LinearOrder κ] [Fintype κ] (q t : F) (e r : ℕ)
    (ks : List ℕ) : MvPolynomial κ F :=
  ∑ i : κ, (-1 : MvPolynomial κ F)^earlier univ i * deltaOn (univ.erase i) X *
    (elemProduct (univ.erase i) X ks * numerPoly (univ.erase i) i q t e r)

theorem eval_clearedRow (y : κ → F) (hy : Function.Injective y)
    (q t : F) (e r : ℕ) (ks : List ℕ) :
    eval y (clearedRow κ q t e r ks) = deltaOn univ y * elemRow y q t e r ks := by
  rw [deltaOn_mul_elemRow y hy]
  simp only [clearedRow, map_sum, map_mul, map_pow, map_neg, map_one,
    eval_deltaOn, eval_elemProduct, eval_numerPoly]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

structure DeletionRows (ι F : Type*) [Field F] where
  empty : ι
  weight : ι → ℕ
  lower : ι → Finset ι
  lt : ∀ i, ∀ j ∈ lower i, weight j < weight i
  diag : ι → F
  entry : ι → ι → F
  ne : ∀ i, i ≠ empty → diag i ≠ 0

namespace DeletionRows
variable {ι F : Type*} [Field F] (D : DeletionRows ι F)

def moment (i : ι) : F := by
  classical
  exact if i = D.empty then 1 else
    -(∑ j ∈ (D.lower i).attach, D.entry i j.val * moment j.val) / D.diag i
termination_by D.weight i
decreasing_by exact D.lt i j.val j.property

theorem moment_empty : D.moment D.empty = 1 := by
  rw [moment, if_pos rfl]

theorem moment_rec {i : ι} (hi : i ≠ D.empty) :
    D.moment i = -(∑ j ∈ D.lower i, D.entry i j * D.moment j) / D.diag i := by
  rw [moment, if_neg hi, ← Finset.sum_attach (D.lower i) (fun j => D.entry i j * D.moment j)]

def Solves (f : ι → F) : Prop :=
  f D.empty = 1 ∧ ∀ i, i ≠ D.empty →
    D.diag i * f i + ∑ j ∈ D.lower i, D.entry i j * f j = 0

theorem moment_solves : D.Solves D.moment := by
  refine ⟨D.moment_empty, fun i h => ?_⟩
  rw [D.moment_rec h, mul_div_cancel₀ _ (D.ne i h), neg_add_cancel]

theorem moment_unique {f : ι → F} (h : D.Solves f) : f = D.moment := by
  funext i
  induction hw : D.weight i using Nat.strong_induction_on generalizing i with
  | h w ih =>
    by_cases he : i = D.empty
    · rw [he, h.1, D.moment_empty]
    rw [D.moment_rec he, eq_div_iff (D.ne _ he), mul_comm]
    have hs : (∑ j ∈ D.lower i, D.entry i j * f j) =
        ∑ j ∈ D.lower i, D.entry i j * D.moment j := by
      exact sum_congr rfl fun j hj => congrArg (D.entry i j * ·)
        (ih _ ((D.lt i j hj).trans_eq hw) j rfl)
    rw [← hs]
    exact eq_neg_of_add_eq_zero_left (h.2 i he)

end DeletionRows
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {n : ℕ}

def staircase (n : ℕ) : Lex (Fin n →₀ ℕ) :=
  toLex (Finsupp.equivFunOnFinite.symm (fun i : Fin n => n-1-i.val))

end
end BCMacdonald.Ward

/-! The support calculation for (7). No nonvanishing hypothesis on
the scalar coefficients is used in bounding the exponents. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {n : ℕ}

def setExp (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

theorem setExp_apply (s : Finset (Fin n)) (j : Fin n) :
    setExp s j = if j ∈ s then 1 else 0 := by
  simp [setExp, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem prod_vars (F : Type*) [Field F] (s : Finset (Fin n)) :
    (∏ j ∈ s, (X j : MvPolynomial (Fin n) F)) = monomial (setExp s) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [setExp, monomial_zero']
  | @insert j s hj ih =>
    rw [prod_insert hj, ih]
    unfold setExp
    rw [sum_insert hj, X, monomial_mul, one_mul]

def numerExp (i : Fin n) (r : ℕ) : Fin n →₀ ℕ :=
  setExp (Iio i) + Finsupp.single i (r+(n-1-i.val))

theorem numerExp_before (i : Fin n) (r : ℕ) {j : Fin n} (hj : j < i) :
    numerExp i r j = 1 := by
  simp [numerExp, setExp_apply, hj, hj.ne]

theorem numer_hit (i : Fin n) (r : ℕ) (s : Finset (Fin n)) (k : ℕ)
    (hi : i ∉ s) (hk : k ≤ r+(n-1-s.card))
    (h : toLex (numerExp i r) ≤ toLex (setExp s + Finsupp.single i k)) :
    s = Iio i ∧ k = r+(n-1-i.val) := by
  have sub : Iio i ⊆ s := by
    intro j hj
    rw [mem_Iio] at hj
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_contra hn
      apply h.not_gt
      refine Finsupp.Lex.lt_iff.mpr ⟨j, fun a ha => ?_, ?_⟩
      · have hai := ha.trans hj
        change (setExp s + Finsupp.single i k) a = numerExp i r a
        simp [setExp_apply, ih a ha hai, hai.ne', numerExp_before i r hai]
      · change (setExp s + Finsupp.single i k) j < numerExp i r j
        simp [setExp_apply, hn, hj.ne', numerExp_before i r hj]
  have hcard := card_le_card sub
  rw [Fin.card_Iio] at hcard
  have hs : s.card ≤ n-1 := by
    have hu : s ⊆ univ.erase i := fun j hj => mem_erase.mpr
      ⟨fun he => hi (he ▸ hj), mem_univ j⟩
    simpa using card_le_card hu
  have hge : r+(n-1-i.val) ≤ k := by
    by_contra! hlt
    apply h.not_gt
    refine Finsupp.Lex.lt_iff.mpr ⟨i, fun a ha => ?_, ?_⟩
    · change (setExp s + Finsupp.single i k) a = numerExp i r a
      simp [setExp_apply, sub (mem_Iio.mpr ha), ha.ne', numerExp_before i r ha]
    · change (setExp s + Finsupp.single i k) i < numerExp i r i
      simpa [numerExp, setExp_apply, hi] using hlt
  exact ⟨(eq_of_subset_of_card_le sub (by rw [Fin.card_Iio]; omega)).symm, by omega⟩

end
end BCMacdonald.Ward

/-! Equation (7) as a coefficient identity at and above the prescribed
lexicographic exponent. It includes vanishing specializations. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {n : ℕ} {F : Type*} [Field F]

theorem numerPoly_sum (i : Fin n) (q t : F) (e r : ℕ) :
    numerPoly (univ.erase i) i q t e r =
    ∑ d ∈ range n, ∑ s ∈ (univ.erase i).powersetCard d,
      ∑ k ∈ range (r+(n-1-d)+1),
        monomial (setExp s + Finsupp.single i k)
          ((-t)^d * (signPoly q t e r (n-1-d)).coeff k) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hc : (univ.erase i).card = n-1 := by simp
  rw [numerPoly, hc, Nat.sub_add_cancel hn]
  refine sum_congr rfl fun d _ => ?_
  rw [elemOn, mul_sum, sum_mul, Polynomial.eval₂_eq_sum_range' C (Nat.lt_succ_of_le (signPoly_degree q t e r (n-1-d)))]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_vars, C_mul_monomial, mul_one, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [C_mul_X_pow_eq_monomial, monomial_mul]

theorem numerPoly_coeff_ge (i : Fin n) (q t : F) (e r : ℕ) (hr : 0 < r)
    {u : Fin n →₀ ℕ} (hu : toLex (numerExp i r) ≤ toLex u) :
    coeff u (numerPoly (univ.erase i) i q t e r) =
      if numerExp i r = u then (-t)^i.val * (1-q^r*t^(2*(n-1-i.val)+1+e)) else 0 := by
  have hit {d : ℕ} {s : Finset (Fin n)} {k : ℕ}
      (hs : s ∈ (univ.erase i).powersetCard d) (hk : k ∈ range (r+(n-1-d)+1))
      (he : setExp s + Finsupp.single i k = u) :
      s = Iio i ∧ k = r+(n-1-i.val) ∧ d = i.val := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have hi : i ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
    have hh := numer_hit i r s k hi (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hk))
      (by rw [he]; exact hu)
    exact ⟨hh.1, hh.2, by rw [← hcard, hh.1, Fin.card_Iio]⟩
  have hio : Iio i ∈ (univ.erase i).powersetCard i.val := by
    exact mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
      ⟨(mem_Iio.mp hj).ne, mem_univ j⟩, Fin.card_Iio i⟩
  simp only [numerPoly_sum, coeff_sum, coeff_monomial]
  rw [sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
  · rw [sum_eq_single_of_mem (Iio i) hio]
    · rw [sum_eq_single_of_mem (r+(n-1-i.val)) (mem_range.mpr (Nat.lt_succ_self _))]
      · rw [signPoly_top _ _ _ _ _ hr]
        rfl
      · intro k hk hne
        exact if_neg fun he => hne (hit hio hk he).2.1
    · intro s hs hne
      exact sum_eq_zero fun k hk => if_neg fun he => hne (hit hs hk he).1
  · intro d _ hne
    exact sum_eq_zero fun s hs => sum_eq_zero fun k hk =>
      if_neg fun he => hne (hit hs hk he).2.2

open AddMonoidAlgebra

theorem numerPoly_bound (i : Fin n) (q t : F) (e r : ℕ) (hr : 0 < r) :
    (numerPoly (univ.erase i) i q t e r).supDegree toLex ≤ toLex (numerExp i r) := by
  refine Finset.sup_le fun u hu => ?_
  by_contra! h
  have he := numerPoly_coeff_ge i q t e r hr h.le
  exact mem_support_iff.mp hu (he.trans (if_neg fun heq => h.ne (congrArg toLex heq)))

end
end BCMacdonald.Ward

/-! A lexicographic upper bound with a specified coefficient at the bound.
Tracking that coefficient even when it is zero permits specialization. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F : Type*} [Field F]

def LexBound (p : MvPolynomial (Fin n) F) (d : Lex (Fin n →₀ ℕ)) (c : F) : Prop :=
  p.supDegree toLex ≤ d ∧ coeff (ofLex d) p = c

variable {p q : MvPolynomial (Fin n) F} {d b : Lex (Fin n →₀ ℕ)} {c a : F}

theorem coeff_above (h : p.supDegree toLex < d) : coeff (ofLex d) p = 0 := by
  by_contra hn
  have hle := Finset.le_sup (f := toLex) (mem_support_iff.mpr hn)
  exact h.not_ge hle

theorem LexBound.of_leader (h : p.supDegree toLex = d) (hc : p.leadingCoeff toLex = c) :
    LexBound p d c := by
  exact ⟨h.le, by rw [← h, ← leadingCoeff_toLex, hc]⟩

theorem LexBound.degree (h : LexBound p d c) (hc : c ≠ 0) : p.supDegree toLex = d :=
  h.1.eq_or_lt.resolve_right fun hlt => hc (h.2.symm.trans (coeff_above hlt))

theorem LexBound.mul (hp : LexBound p d c) (hq : LexBound q b a) :
    LexBound (p*q) (d+b) (c*a) := by
  have hm : (p*q).supDegree toLex ≤ p.supDegree toLex + q.supDegree toLex :=
    supDegree_mul_le toLex_add
  refine ⟨hm.trans (add_le_add hp.1 hq.1), ?_⟩
  rw [← hp.2, ← hq.2]
  rcases hp.1.eq_or_lt with he | ht
  · rcases hq.1.eq_or_lt with hf | hu
    · by_cases h : p = 0
      · simp [h]
      by_cases k : q = 0
      · simp [k]
      have hne := mul_ne_zero ((leadingCoeff_eq_zero toLex.injective).not.mpr h)
        ((leadingCoeff_eq_zero toLex.injective).not.mpr k)
      rw [← he, ← hf, ← supDegree_mul toLex.injective toLex_add hne h k,
        ← leadingCoeff_toLex, ← leadingCoeff_toLex, ← leadingCoeff_toLex,
        leadingCoeff_mul toLex.injective toLex_add]
    · rw [coeff_above (hm.trans_lt (add_lt_add_of_le_of_lt hp.1 hu)), coeff_above hu, mul_zero]
  · rw [coeff_above (hm.trans_lt (add_lt_add_of_lt_of_le ht hq.1)), coeff_above ht, zero_mul]

theorem LexBound.raise (hp : LexBound p d c) (h : d ≤ b) :
    LexBound p b (if d = b then c else 0) := by
  rcases h.eq_or_lt with rfl | ht
  · simpa using hp
  · exact ⟨hp.1.trans h, by rw [if_neg ht.ne, coeff_above (hp.1.trans_lt ht)]⟩

theorem LexBound.sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial (Fin n) F}
    {g : ι → F} (h : ∀ i ∈ s, LexBound (f i) d (g i)) :
    LexBound (∑ i ∈ s, f i) d (∑ i ∈ s, g i) := by
  refine ⟨supDegree_sum_le.trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  rw [coeff_sum]
  exact sum_congr rfl fun i hi => (h i hi).2

theorem numerPoly_lex (i : Fin n) (q t : F) (e r : ℕ) (hr : 0 < r) :
    LexBound (numerPoly (univ.erase i) i q t e r) (toLex (numerExp i r))
      ((-t)^i.val * (1-q^r*t^(2*(n-1-i.val)+1+e))) := by
  exact ⟨numerPoly_bound i q t e r hr,
    (numerPoly_coeff_ge i q t e r hr le_rfl).trans (if_pos rfl)⟩

end
end BCMacdonald.Ward

/-! Initial subsets give the leaders on a deleted alphabet. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {n : ℕ}

def firstAway (i : Fin n) (d : ℕ) : Finset (Fin n) :=
  (univ.erase i).filter (fun j => if j < i then j.val < d else j.val ≤ d)

theorem mem_firstAway {i j : Fin n} {d : ℕ} :
    j ∈ firstAway i d ↔ j ≠ i ∧ (if j < i then j.val < d else j.val ≤ d) := by
  simp [firstAway]

theorem firstAway_card (i : Fin n) (d : ℕ) (hd : d < n) :
    (firstAway i d).card = d := by
  let k : Fin n := ⟨d,hd⟩
  have hk : k.val = d := rfl
  by_cases h : d ≤ i.val
  · have he : firstAway i d = Iio k := by
      ext j
      rw [mem_firstAway, mem_Iio]
      split <;> omega
    rw [he, Fin.card_Iio, hk]
  · have he : firstAway i d = (Iic k).erase i := by
      ext j
      rw [mem_firstAway, mem_erase, mem_Iic]
      split <;> omega
    rw [he, card_erase_of_mem (mem_Iic.mpr (show i ≤ k by omega)), Fin.card_Iic, hk]
    omega

theorem firstAway_mem (i : Fin n) (d : ℕ) (hd : d < n) :
    firstAway i d ∈ (univ.erase i).powersetCard d :=
  mem_powersetCard.mpr ⟨filter_subset _ _, firstAway_card i d hd⟩

theorem firstAway_hit {i : Fin n} {d : ℕ} (hd : d < n) {s : Finset (Fin n)}
    (hs : s ∈ (univ.erase i).powersetCard d)
    (h : toLex (setExp (firstAway i d)) ≤ toLex (setExp s)) : s = firstAway i d := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  symm
  apply eq_of_subset_of_card_le _ (by rw [hc, firstAway_card i d hd])
  intro j hj
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_contra hn
    apply h.not_gt
    refine Finsupp.Lex.lt_iff.mpr ⟨j, fun k hk => ?_, ?_⟩
    · change setExp s k = setExp (firstAway i d) k
      by_cases hki : k = i
      · subst k
        have hi : i ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
        simp [setExp_apply, hi, mem_firstAway]
      have hkm : k ∈ firstAway i d := by
        rw [mem_firstAway] at hj ⊢
        split_ifs at * <;> omega
      simp only [setExp_apply, if_pos hkm, if_pos (ih k hk hkm)]
    · change setExp s j < setExp (firstAway i d) j
      simp [setExp_apply, hn, hj]

variable (F : Type*) [Field F]

theorem elemOn_lex (i : Fin n) (d : ℕ) (hd : d < n) :
    LexBound (elemOn (univ.erase i) (X : Fin n → MvPolynomial (Fin n) F) d)
      (toLex (setExp (firstAway i d))) 1 := by
  have hg (u : Fin n →₀ ℕ) (hu : toLex (setExp (firstAway i d)) ≤ toLex u) :
      coeff u (elemOn (univ.erase i) (X : Fin n → MvPolynomial (Fin n) F) d) =
        if setExp (firstAway i d) = u then 1 else 0 := by
    simp only [elemOn, prod_vars, coeff_sum, coeff_monomial]
    rw [sum_eq_single_of_mem _ (firstAway_mem i d hd)]
    intro s hs hne
    exact if_neg fun he => hne (firstAway_hit hd hs (by rw [he]; exact hu))
  refine ⟨Finset.sup_le ?_, (hg _ le_rfl).trans (if_pos rfl)⟩
  intro u hu
  by_contra! h
  exact mem_support_iff.mp hu ((hg u h.le).trans (if_neg fun he => h.ne (congrArg toLex he)))

def deletedExp (i : Fin n) (ks : List ℕ) : Lex (Fin n →₀ ℕ) :=
  (ks.map fun d => toLex (setExp (firstAway i d))).sum

theorem elemProduct_lex (i : Fin n) (ks : List ℕ) (hk : ∀ d ∈ ks, d < n) :
    LexBound (elemProduct (univ.erase i) (X : Fin n → MvPolynomial (Fin n) F) ks)
      (deletedExp i ks) 1 := by
  induction ks with
  | nil =>
    simp only [elemProduct, List.map_nil, List.prod_nil, deletedExp, List.sum_nil]
    simpa using (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) (1:F))
      (leadingCoeff_toLex_C (1:F)))
  | cons d ks ih =>
    have h := (elemOn_lex F i d (hk _ List.mem_cons_self)).mul
      (ih fun a ha => hk a (List.mem_cons_of_mem _ ha))
    rw [one_mul] at h
    exact h

end
end BCMacdonald.Ward

/-! Insert a top row into a product of deleted columns. Moving the
distinguished letter into a column with d other letters preserves the
largest exponent precisely when its zero-based position is at most d. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {n : ℕ}

def fullColumn (n d : ℕ) : Lex (Fin n →₀ ℕ) :=
  toLex (setExp (univ.filter fun j : Fin n => j.val ≤ d))

def placedColumn (i : Fin n) (d : ℕ) : Lex (Fin n →₀ ℕ) :=
  toLex (setExp (firstAway i d) + Finsupp.single i (1:ℕ))

theorem placed_eq (i : Fin n) (d : ℕ) (h : i.val ≤ d) :
    placedColumn i d = fullColumn n d := by
  apply ofLex.injective
  ext j
  change (setExp (firstAway i d) + Finsupp.single i (1:ℕ)) j =
    setExp (univ.filter fun a : Fin n => a.val ≤ d) j
  simp only [Finsupp.add_apply, setExp_apply, mem_firstAway, Finsupp.single_apply,
    mem_filter, mem_univ, true_and]
  split_ifs <;> omega

theorem placed_lt (i : Fin n) (d : ℕ) (h : d < i.val) :
    placedColumn i d < fullColumn n d := by
  let k : Fin n := ⟨d, h.trans i.isLt⟩
  have hk : k.val = d := rfl
  refine Finsupp.Lex.lt_iff.mpr ⟨k, fun j hj => ?_, ?_⟩
  · change (setExp (firstAway i d) + Finsupp.single i (1:ℕ)) j =
      setExp (univ.filter fun a : Fin n => a.val ≤ d) j
    simp only [Finsupp.add_apply, setExp_apply, mem_firstAway, Finsupp.single_apply,
      mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  · change (setExp (firstAway i d) + Finsupp.single i (1:ℕ)) k <
      setExp (univ.filter fun a : Fin n => a.val ≤ d) k
    simp only [Finsupp.add_apply, setExp_apply, mem_firstAway, Finsupp.single_apply,
      mem_filter, mem_univ, true_and]
    split_ifs <;> omega

def shapeExp (n : ℕ) (ks : List ℕ) : Lex (Fin n →₀ ℕ) := (ks.map (fullColumn n)).sum

def placedExp (i : Fin n) (ks : List ℕ) : Lex (Fin n →₀ ℕ) :=
  deletedExp i ks + toLex (Finsupp.single i ks.length)

def tiedCount (n : ℕ) : List ℕ → ℕ
  | [] => n
  | d :: ks => min (d+1) (tiedCount n ks)

theorem tied_bounds (n : ℕ) (ks : List ℕ) (hn : 0 < n) :
    0 < tiedCount n ks ∧ tiedCount n ks ≤ n := by
  induction ks with
  | nil => exact ⟨hn, le_rfl⟩
  | cons d ks ih =>
    rw [tiedCount]
    omega

theorem placed_cons (i : Fin n) (d : ℕ) (ks : List ℕ) :
    placedExp i (d::ks) = placedColumn i d + placedExp i ks := by
  simp only [placedExp, placedColumn, deletedExp, List.map_cons, List.sum_cons, List.length_cons,
    Finsupp.single_add, toLex_add]
  ac_rfl

theorem placed_compare (i : Fin n) (ks : List ℕ) :
    (i.val < tiedCount n ks → placedExp i ks = shapeExp n ks) ∧
    (tiedCount n ks ≤ i.val → placedExp i ks < shapeExp n ks) := by
  induction ks with
  | nil =>
    constructor
    · intro _
      simp [placedExp, deletedExp, shapeExp]
    · exact fun h => (i.isLt.not_ge h).elim
  | cons d ks ih =>
    rw [placed_cons, tiedCount, show shapeExp n (d::ks) = fullColumn n d + shapeExp n ks by
      simp [shapeExp]]
    constructor
    · intro h
      rw [placed_eq i d (by omega), ih.1 (by omega)]
    · intro h
      by_cases hd : i.val ≤ d
      · rw [placed_eq i d hd]
        exact add_lt_add_right (ih.2 (by omega)) _
      · have hl := placed_lt i d (by omega)
        by_cases ht : i.val < tiedCount n ks
        · rw [ih.1 ht]
          exact add_lt_add_left hl _
        · exact add_lt_add hl (ih.2 (by omega))

end
end BCMacdonald.Ward

/-! Every nonempty partition occurs by adding a row to deleted columns. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {n : ℕ}

theorem countAbove (f : Fin n → ℕ) (hf : Antitone f) (j : Fin n) (r : ℕ) :
    j.val < (univ.filter fun i => r < f i).card ↔ r < f j := by
  constructor
  · intro h
    by_contra hn
    have hs : (univ.filter fun i => r < f i) ⊆ Iio j := by
      intro i hi
      apply mem_Iio.mpr
      by_contra! hji
      exact hn (lt_of_lt_of_le (mem_filter.mp hi).2 (hf hji))
    have hc := card_le_card hs
    rw [Fin.card_Iio] at hc
    exact h.not_ge hc
  · intro h
    have hs : Iic j ⊆ (univ.filter fun i => r < f i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, h.trans_le (hf (mem_Iic.mp hi))⟩
    have hc := card_le_card hs
    rw [Fin.card_Iic] at hc
    exact hc

theorem shape_trunc (f : Fin n → ℕ) (hf : Antitone f) (j : Fin n) (r : ℕ) (hr : r ≤ f j) :
    ∃ ks : List ℕ, ks.length = r ∧ (∀ d ∈ ks, d < n) ∧
      ∀ i, ofLex (shapeExp n ks) i = min (f i) r := by
  induction r with
  | zero =>
    exact ⟨[], rfl, by simp, fun i => by simp [shapeExp]⟩
  | succ r ih =>
    obtain ⟨ks,hl,hk,he⟩ := ih (by omega)
    let m := (univ.filter fun i => r < f i).card
    have hm : j.val < m := (countAbove f hf j r).mpr hr
    have hu : m ≤ n := by simpa [m] using
      (card_le_univ (univ.filter fun i => r < f i))
    refine ⟨(m-1)::ks, by simp [hl], ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      exact hk d hd
    intro i
    change setExp (univ.filter fun a : Fin n => a.val ≤ m-1) i + ofLex (shapeExp n ks) i = _
    simp only [setExp_apply, he, mem_filter, mem_univ, true_and]
    have hi : i.val < m ↔ r < f i := countAbove f hf i r
    split <;> omega

theorem shape_cover {d : Lex (Fin n →₀ ℕ)} (hd : Antitone ⇑(ofLex d)) (hn : d ≠ 0) :
    ∃ ks : List ℕ, 0 < ks.length ∧ (∀ a ∈ ks, a < n) ∧ shapeExp n ks = d := by
  have hx : ∃ i, 0 < ofLex d i := by
    by_contra! h
    apply hn
    apply ofLex.injective
    ext i
    exact Nat.eq_zero_of_le_zero (h i)
  obtain ⟨i,hi⟩ := hx
  let j : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have hj (k : Fin n) := hd (show j ≤ k from Nat.zero_le _)
  obtain ⟨ks,hl,hk,he⟩ := shape_trunc _ hd j _ le_rfl
  refine ⟨ks, hl.symm ▸ hi.trans_le (hj i), hk, ?_⟩
  apply ofLex.injective
  ext k
  exact (he k).trans (min_eq_left (hj k))

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ}

def stairs (s : Finset (Fin n)) : Lex (Fin n →₀ ℕ) :=
  toLex (Finsupp.equivFunOnFinite.symm
    (fun i => if i ∈ s then (s.filter (i < ·)).card else 0))

theorem stairs_univ : stairs (univ : Finset (Fin n)) = staircase n := by
  apply ofLex.injective
  ext i
  change (if i ∈ (univ : Finset (Fin n)) then (univ.filter (i < ·)).card else 0) = n-1-i.val
  rw [if_pos (mem_univ i), show univ.filter (i < ·) = Ioi i by ext; simp, Fin.card_Ioi]

theorem LexBound.prod_one {F ι : Type*} [Field F] {s : Finset ι}
    {f : ι → MvPolynomial (Fin n) F} {d : ι → (Fin n →₀ ℕ)}
    (h : ∀ i ∈ s, LexBound (f i) (toLex (d i)) 1) :
    LexBound (∏ i ∈ s, f i) (toLex (∑ i ∈ s, d i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) (1:F))
      (leadingCoeff_toLex_C (1:F)))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, toLex_add]
    simpa only [one_mul] using (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem deltaOn_lex (F : Type*) [Field F] (s : Finset (Fin n)) :
    LexBound (deltaOn s (X : Fin n → MvPolynomial (Fin n) F)) (stairs s) 1 := by
  let d := fun i j : Fin n => if i < j then Finsupp.single i (1:ℕ) else 0
  have da (i j k : Fin n) : d i j k = if i < j then (if i = k then 1 else 0) else 0 := by
    by_cases h : i < j <;> simp [d, h, Finsupp.single_apply]
  have he : stairs s = toLex (∑ i ∈ s, ∑ j ∈ s, d i j) := by
    apply ofLex.injective
    ext k
    change (if k ∈ s then (s.filter (k < ·)).card else 0) = (∑ i ∈ s, ∑ j ∈ s, d i j) k
    simp only [Finsupp.finset_sum_apply]
    by_cases hk : k ∈ s
    · rw [if_pos hk, sum_eq_single_of_mem k hk]
      · simp [da]
      · intro i _ hne
        exact sum_eq_zero fun j _ => by simp [da, hne]
    · rw [if_neg hk]
      symm
      exact sum_eq_zero fun i hi => sum_eq_zero fun j _ => by
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        simp [da, hne]
  rw [he, deltaOn]
  refine LexBound.prod_one fun i _ => LexBound.prod_one fun j _ => ?_
  by_cases hij : i < j
  · have hxdeg (k : Fin n) : (X k : MvPolynomial (Fin n) F).supDegree toLex =
        toLex (Finsupp.single k 1) := by
      change (Finsupp.single (Finsupp.single k 1) (1 : F)).support.sup toLex = _
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sup_singleton]
    have hdeg : (-(X j : MvPolynomial (Fin n) F)).supDegree toLex <
        (X i : MvPolynomial (Fin n) F).supDegree toLex := by
      rw [supDegree_neg, hxdeg, hxdeg]
      exact Finsupp.Lex.single_lt_iff.mpr hij
    simp only [d, if_pos hij, sub_eq_add_neg]
    apply LexBound.of_leader
    · rw [supDegree_add_eq_left hdeg, hxdeg]
    · rw [leadingCoeff_add_eq_left hdeg, leadingCoeff_toLex, hxdeg]
      simp [X]
  · simp only [d, if_neg hij]
    simpa using (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) (1:F))
      (leadingCoeff_toLex_C (1:F)))

theorem deltaOn_leader (F : Type*) [Field F] (s : Finset (Fin n)) :
    (deltaOn s (X : Fin n → MvPolynomial (Fin n) F)).supDegree toLex = stairs s ∧
    (deltaOn s (X : Fin n → MvPolynomial (Fin n) F)).leadingCoeff toLex = 1 := by
  have h := deltaOn_lex F s
  exact ⟨h.degree one_ne_zero, by rw [leadingCoeff_toLex, h.degree one_ne_zero]; exact h.2⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {κ R : Type*} [LinearOrder κ] [CommRing R]

variable {F : Type*} [Field F] [Fintype κ]

def minorPoly (F : Type*) [Field F] (i : κ) : MvPolynomial κ F :=
  (-1)^earlier univ i * deltaOn (univ.erase i) X

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def rowTerm {n : ℕ} (q t : F) (e r : ℕ) (ks : List ℕ) (i : Fin n) : MvPolynomial (Fin n) F :=
  minorPoly F i * (elemProduct (univ.erase i) X ks * numerPoly (univ.erase i) i q t e r)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {n : ℕ} {F : Type*} [Field F]

theorem earlier_univ (i : Fin n) : earlier univ i = i.val := by
  rw [earlier, show univ.filter (· < i) = Iio i by ext; simp, Fin.card_Iio]

theorem stairs_numer (i : Fin n) (r : ℕ) :
    stairs (univ.erase i) + toLex (numerExp i r) =
      staircase n + toLex (Finsupp.single i r) := by
  apply ofLex.injective
  ext j
  change (if j ∈ univ.erase i then ((univ.erase i).filter (j < ·)).card else 0) +
    numerExp i r j = (n-1-j.val) + (Finsupp.single i r) j
  have he : (univ.erase i).filter (j < ·) = (Ioi j).erase i := by ext; simp
  simp only [he, numerExp, Finsupp.add_apply, setExp_apply, mem_Iio]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [card_erase_of_mem (mem_Ioi.mpr hj), Fin.card_Ioi]
    simp [hj, hj.ne]
    omega
  · simp
    omega
  · rw [erase_eq_of_notMem (show i ∉ Ioi j by simp [hj.not_gt]), Fin.card_Ioi]
    simp [hj.ne', hj.not_gt]

theorem minor_lex (F : Type*) [Field F] (i : Fin n) :
    LexBound (minorPoly F i) (stairs (univ.erase i)) ((-1:F)^i.val) := by
  have h := (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) ((-1:F)^i.val))
    (leadingCoeff_toLex_C _)).mul (deltaOn_lex F (univ.erase i))
  rw [zero_add, mul_one, map_pow, map_neg, map_one] at h
  rw [minorPoly, earlier_univ]
  exact h

end
end BCMacdonald.Ward

/-! Equations (7) and (8) for the actual polynomial rows. The number
of tied positions is the smallest full column height. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra Finset MvPolynomial
noncomputable section

variable {n : ℕ} {F : Type*} [Field F]

def tieCoeff (q t : F) (e r n j : ℕ) := t^j * (1-q^r*t^(2*(n-1-j)+1+e))

theorem rowTerm_lex (i : Fin n) (q t : F) (e : ℕ) (ks : List ℕ)
    (hr : 0 < ks.length) (hk : ∀ d ∈ ks, d < n) :
    LexBound (rowTerm q t e ks.length ks i) (staircase n + placedExp i ks)
      (tieCoeff q t e ks.length n i.val) := by
  have h := (minor_lex F i).mul
    ((elemProduct_lex F i ks hk).mul (numerPoly_lex i q t e ks.length hr))
  rw [one_mul, ← mul_assoc ((-1:F)^i.val), ← mul_pow, neg_mul_neg, one_mul] at h
  have he : stairs (univ.erase i) + (deletedExp i ks + toLex (numerExp i ks.length)) =
      staircase n + placedExp i ks := by
    rw [add_comm (deletedExp i ks), ← add_assoc, stairs_numer, placedExp]
    ac_rfl
  rw [he] at h
  exact h

theorem rowTerm_tied (i : Fin n) (q t : F) (e : ℕ) (ks : List ℕ)
    (hr : 0 < ks.length) (hk : ∀ d ∈ ks, d < n) :
    LexBound (rowTerm q t e ks.length ks i) (staircase n + shapeExp n ks)
      (if i.val < tiedCount n ks then tieCoeff q t e ks.length n i.val else 0) := by
  have h := rowTerm_lex i q t e ks hr hk
  split
  next hi => rwa [← (placed_compare i ks).1 hi]
  next hi =>
    have ht := add_lt_add_right ((placed_compare i ks).2 (le_of_not_gt hi)) (staircase n)
    simpa only [if_neg ht.ne] using h.raise ht.le

theorem tieCoeff_sum (q t : F) (e r k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then tieCoeff q t e r n i.val else 0) =
      finitePivot q t n r k e := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then tieCoeff q t e r n j else 0),
    ← sum_filter, show (range n).filter (· < k) = range k by
      ext j; simp only [mem_filter, mem_range]; omega]
  have h := sum_tied_leaders q t n r 0 k e (by omega)
  simp only [zero_add, Nat.sub_zero, pow_zero, one_mul] at h
  simp only [tieCoeff, show ∀ j, n-1-j = n-(j+1) by intro j; omega]
  exact h

theorem clearedRow_lex (q t : F) (e : ℕ) (ks : List ℕ)
    (hn : 0 < n) (hr : 0 < ks.length) (hk : ∀ d ∈ ks, d < n) :
    LexBound (clearedRow (Fin n) q t e ks.length ks) (staircase n + shapeExp n ks)
      (finitePivot q t n ks.length (tiedCount n ks) e) := by
  rw [← tieCoeff_sum q t _ _ _ (tied_bounds n ks hn).2]
  exact LexBound.sum (s := univ) (f := rowTerm q t e ks.length ks)
    (fun i _ => rowTerm_tied i q t e ks hr hk)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F G : Type*} [Field F] [Field G] (φ : F →+* G)

theorem cheb_map (u v w : F) (d : ℕ) :
    (cheb u v w d).map φ = cheb (φ u) (φ v) (φ w) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | k+2 =>
      rw [cheb, cheb, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
        ih (k+1) (by omega), ih k (by omega)]

variable {κ : Type*}

variable [LinearOrder κ]

end
end BCMacdonald.Ward
