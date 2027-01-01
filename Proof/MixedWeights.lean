import Proof.BoxSpectrum

/-! Lexicographic bounds in the field of rational functions in the nodes.
Clear by a monic polynomial for each bound. This also handles a vanishing
coefficient without introducing a degree for the zero rational function. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x y : E}
    {d d' : Lex (Fin n →₀ ℕ)} {c c' : F}

theorem LexBound.plus {p r : MvPolynomial (Fin n) F}
    (hp : LexBound p d c) (hr : LexBound r d c') : LexBound (p+r) d (c+c') :=
  ⟨supDegree_add_le.trans (sup_le hp.1 hr.1), by rw [coeff_add, hp.2, hr.2]⟩

theorem LexBound.minus {p r : MvPolynomial (Fin n) F}
    (hp : LexBound p d c) (hr : LexBound r d c') : LexBound (p-r) d (c-c') := by
  simpa [sub_eq_add_neg] using hp.plus (hr.scale (-1))

def MixLead (φ : MvPolynomial (Fin n) F →+* E) (x : E) (d : Lex (Fin n →₀ ℕ)) (c : F) : Prop :=
  ∃ (u p : MvPolynomial (Fin n) F) (b : Lex (Fin n →₀ ℕ)),
    LexBound u b 1 ∧ LexBound p (d+b) c ∧ x * φ u = φ p

theorem LexBound.intoMix {p : MvPolynomial (Fin n) F} (h : LexBound p d c)
    (φ : MvPolynomial (Fin n) F →+* E) : MixLead φ (φ p) d c := by
  refine ⟨1,p,0,?_,by simpa using h, by simp⟩
  simpa using (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) (1:F))
    (leadingCoeff_toLex_C (1:F)))

theorem MixLead.of_zero : MixLead φ 0 d 0 := by
  have h : LexBound (0 : MvPolynomial (Fin n) F) d 0 := by
    constructor
    · change (∅ : Finset (Fin n →₀ ℕ)).sup toLex ≤ d
      simp
    · simp
  simpa using h.intoMix φ

theorem MixLead.const (φ : MvPolynomial (Fin n) F →+* E) (c : F) :
    MixLead φ (φ (C c)) 0 c :=
  (LexBound.of_leader (supDegree_toLex_C c) (leadingCoeff_toLex_C c)).intoMix φ

theorem MixLead.unique (hφ : Function.Injective φ)
    (hx : MixLead φ x d c) (hy : MixLead φ x d c') : c = c' := by
  obtain ⟨u,p,b,hu,hp,h⟩ := hx
  obtain ⟨v,r,a,hv,hr,g⟩ := hy
  have he : p*v = r*u := hφ (by rw [map_mul, map_mul, ← h, ← g, mul_right_comm])
  have hf := (hp.mul hv).2
  rw [he, add_right_comm, (hr.mul hu).2, mul_one, mul_one] at hf
  exact hf.symm

theorem MixLead.plus (hx : MixLead φ x d c) (hy : MixLead φ y d c') :
    MixLead φ (x+y) d (c+c') := by
  obtain ⟨u,p,b,hu,hp,h⟩ := hx
  obtain ⟨v,r,a,hv,hr,g⟩ := hy
  refine ⟨u*v,p*v+r*u,b+a,by simpa using hu.mul hv,?_,?_⟩
  · have h₁ := hp.mul hv
    have h₂ := hr.mul hu
    rw [add_assoc, mul_one] at h₁
    rw [add_right_comm, add_assoc, mul_one] at h₂
    exact h₁.plus h₂
  · rw [map_add, map_mul, map_mul, map_mul, ← h, ← g]
    ring

theorem MixLead.mul (hx : MixLead φ x d c) (hy : MixLead φ y d' c') :
    MixLead φ (x*y) (d+d') (c*c') := by
  obtain ⟨u,p,b,hu,hp,h⟩ := hx
  obtain ⟨v,r,a,hv,hr,g⟩ := hy
  refine ⟨u*v,p*r,b+a,by simpa using hu.mul hv,?_,?_⟩
  · rw [add_add_add_comm]
    exact hp.mul hr
  · rw [map_mul, map_mul, ← h, ← g]
    ring

theorem MixLead.sum {ι : Type*} {s : Finset ι} {f : ι → E} {g : ι → F}
    (h : ∀ i ∈ s, MixLead φ (f i) d (g i)) :
    MixLead φ (∑ i ∈ s, f i) d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MixLead.of_zero (φ := φ) (d := d))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

theorem MixLead.prod {ι : Type*} {s : Finset ι} {f : ι → E} {g : ι → F}
    (h : ∀ i ∈ s, MixLead φ (f i) 0 (g i)) :
    MixLead φ (∏ i ∈ s, f i) 0 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MixLead.const φ 1)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    simpa only [zero_add] using
      (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {i j : Fin n}

theorem mix_X_bound (i : Fin n) :
    LexBound (X i : MvPolynomial (Fin n) F) (toLex (Finsupp.single i 1)) 1 := by
  constructor
  · change (Finsupp.single (Finsupp.single i 1) (1 : F)).support.sup toLex ≤ _
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sup_singleton]
  · simp [X]

theorem mix_linear_bound (h : i < j) (c a : F) :
    LexBound (C c * X i - C a * X j) (toLex (Finsupp.single i 1)) c := by
  have he : toLex (Finsupp.single j (1:ℕ)) < toLex (Finsupp.single i 1) :=
    Finsupp.Lex.single_lt_iff.mpr h
  have hr := ((mix_X_bound j).scale a).raise he.le
  rw [if_neg he.ne] at hr
  simpa only [mul_one, sub_zero] using ((mix_X_bound i).scale c).minus hr

theorem mix_linear_frac (hφ : Function.Injective φ) (h : i < j) (c a : F) :
    MixLead φ ((φ (C c) * φ (X i) - φ (C a) * φ (X j)) /
      (φ (X i)-φ (X j))) 0 c := by
  have hu : LexBound (X i - X j : MvPolynomial (Fin n) F) (toLex (Finsupp.single i 1)) 1 := by
    simpa using mix_linear_bound h (1:F) 1
  refine ⟨X i-X j,C c * X i - C a * X j,_,hu,by rw [zero_add]; exact mix_linear_bound h c a,?_⟩
  have hn : φ (X i) - φ (X j) ≠ 0 :=
    sub_ne_zero.mpr (fun he => h.ne (X_injective (hφ he)))
  rw [map_sub, map_sub, map_mul, map_mul, div_mul_cancel₀ _ hn]

theorem mix_ratio_bound (hφ : Function.Injective φ) (h : j ≠ i) (a : F) :
    MixLead φ ((φ (X i) - φ (C a) * φ (X j)) / (φ (X i)-φ (X j))) 0
      (if j < i then a else 1) := by
  rcases h.lt_or_gt with hj|hj
  · rw [if_pos hj, ← neg_div_neg_eq, neg_sub, neg_sub]
    simpa using mix_linear_frac hφ hj a 1
  · rw [if_neg hj.not_gt]
    simpa using mix_linear_frac hφ hj 1 a

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F : Type*} [Field F]

def mixScale (i : Fin n) (w : F) : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval (Function.update X i (C w * X i))

theorem mixScale_coeff (i : Fin n) (w : F) (p : MvPolynomial (Fin n) F)
    (d : Fin n →₀ ℕ) : coeff d (mixScale i w p) = coeff d p * w^(d i) := by
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    by_cases hd : d = 0
    · simp [mixScale,hd]
    · simp [mixScale,coeff_C,Ne.symm hd]
  | add p r hp hr => rw [map_add, coeff_add, hp, hr, coeff_add, add_mul]
  | mul_X p j hp =>
    rw [map_mul, mixScale, aeval_X]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, ← mul_assoc, mul_comm _ (C w), mul_assoc,
        coeff_C_mul, coeff_mul_X', coeff_mul_X']
      split
      · next hi =>
        have hn := Finsupp.mem_support_iff.mp hi
        rw [← mixScale, hp,
          Finsupp.tsub_apply, Finsupp.single_eq_same,
          ← mul_assoc, mul_comm w, mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
      · ring
    · rw [Function.update_of_ne hj, coeff_mul_X', coeff_mul_X']
      split
      · rw [← mixScale, hp,
          Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hj), Nat.sub_zero]
      · ring

theorem LexBound.mixScale {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)} {c : F}
    (hp : LexBound p d c) (i : Fin n) (w : F) :
    LexBound (mixScale i w p) d (c*w^(ofLex d i)) := by
  constructor
  · apply Finset.sup_le
    intro e he
    have hcoeff : coeff e (Ward.mixScale i w p) ≠ 0 := mem_support_iff.mp he
    have hpcoeff : coeff e p ≠ 0 := by
      intro hz
      rw [mixScale_coeff, hz, zero_mul] at hcoeff
      exact hcoeff rfl
    exact (Finset.le_sup (f := toLex) (mem_support_iff.mpr hpcoeff)).trans hp.1
  · rw [mixScale_coeff, hp.2]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial Finset
noncomputable section

variable {ι F : Type*} [DecidableEq ι] [Field F]

def mixWeight (s : Finset ι) (a ρ : ι → F) (i : ι) :=
  (1-ρ i) * ∏ j ∈ s.erase i, ((a i - ρ j*a j)/(a i-a j))

omit [DecidableEq ι] in
private theorem mix_degree_nodes (s : Finset ι) (a : ι → F) :
    (∏ i ∈ s, (X - C (a i))).degree = (s.card : WithBot ℕ) := by
  rw [degree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
  simp

theorem mix_fraction_poly (s : Finset ι) (a ρ : ι → F)
    (hinj : Set.InjOn a s) :
    (∏ i ∈ s, (X - C (ρ i*a i))) - (∏ i ∈ s, (X - C (a i))) =
      ∑ i ∈ s, C (a i * mixWeight s a ρ i) *
        ∏ j ∈ s.erase i, (X - C (a j)) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s hinj
  · have hm := monic_prod_X_sub_C (fun i => ρ i*a i) s
    have hn := monic_prod_X_sub_C a s
    have h := degree_sub_lt ((mix_degree_nodes s (fun i => ρ i*a i)).trans
      (mix_degree_nodes s a).symm) hm.ne_zero (hm.trans hn.symm)
    exact h.trans_eq (mix_degree_nodes s _)
  · by_cases hs : s.Nonempty
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        (lt_of_le_of_lt (natDegree_sum_le_of_forall_le s _ (n := s.card - 1) ?_) ?_))
      · intro i hi
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (a j)]
        simp [card_erase_of_mem hi]
      · exact Nat.sub_lt (card_pos.mpr hs) Nat.one_pos
    · simp [not_nonempty_iff_eq_empty.mp hs]
  · intro i hi
    simp only [eval_sub, eval_prod, eval_X, eval_C, eval_finset_sum, eval_mul]
    rw [prod_eq_zero (f := fun j => a i - a j) hi (sub_self (a i)), sub_zero,
      sum_eq_single_of_mem i hi]
    · have hne : (∏ j ∈ s.erase i, (a i-a j)) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
        exact fun e => (mem_erase.mp hj).1 (hinj (mem_erase.mp hj).2 hi e.symm)
      rw [← mul_prod_erase s (fun j => a i - ρ j*a j) hi, mixWeight,
        prod_div_distrib]
      field_simp [hne]
    · intro j hj hji
      rw [prod_eq_zero (f := fun k => a i - a k)
        (mem_erase.mpr ⟨Ne.symm hji,hi⟩) (sub_self (a i)), mul_zero]

theorem mix_fraction_eval (s : Finset ι) (a ρ : ι → F) (x : F)
    (hinj : Set.InjOn a s) :
    (∏ i ∈ s, (x-ρ i*a i)) - (∏ i ∈ s, (x-a i)) =
      ∑ i ∈ s, a i*mixWeight s a ρ i * ∏ j ∈ s.erase i, (x-a j) := by
  simpa only [eval_sub, eval_prod, eval_X, eval_C, eval_finset_sum, eval_mul] using
    congrArg (eval x) (mix_fraction_poly s a ρ hinj)

omit [DecidableEq ι] in
private theorem mix_scale_nodes (s : Finset ι) (a ρ : ι → F) (x : F) (hx : x ≠ 0) :
    x^s.card * (∏ i ∈ s, (x⁻¹-ρ i*a i)) = ∏ i ∈ s, (1-ρ i*a i*x) := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, mul_inv_cancel₀ hx, mul_comm x]

theorem mix_fraction_low [Infinite F] (s : Finset ι) (a ρ : ι → F)
    (hinj : Set.InjOn a s) :
    lowProd s (fun i => ρ i*a i) - lowProd s a =
      X * (∑ i ∈ s, C (a i*mixWeight s a ρ i) * lowProd (s.erase i) a) := by
  apply Polynomial.funext
  intro x
  simp only [lowProd, eval_sub, eval_prod, eval_one, eval_mul, eval_C, eval_X, eval_finset_sum]
  by_cases hx : x = 0
  · simp [hx]
  have hscale : x^s.card * (∏ i ∈ s, (x⁻¹-a i)) = ∏ i ∈ s, (1-a i*x) := by
    simpa using mix_scale_nodes s a (fun _ => 1) x hx
  rw [← mix_scale_nodes s a ρ x hx, ← hscale,
    ← mul_sub, mix_fraction_eval s a ρ _ hinj, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hscaleE : x^(s.erase i).card * (∏ j ∈ s.erase i, (x⁻¹-a j)) =
      ∏ j ∈ s.erase i, (1-a j*x) := by
    simpa using mix_scale_nodes (s.erase i) a (fun _ => 1) x hx
  rw [← hscaleE, ← Finset.card_erase_add_one hi, pow_succ]
  ring

theorem mix_zero (s : Finset ι) (a ρ : ι → F)
    (hinj : Set.InjOn a s) (ha : ∀ i ∈ s, a i ≠ 0) :
    ∑ i ∈ s, mixWeight s a ρ i = 1 - ∏ i ∈ s, ρ i := by
  have h := mix_fraction_eval s a ρ 0 hinj
  have h₁ : ∏ i ∈ s, (0-ρ i*a i) = (∏ i ∈ s, ρ i) * ∏ i ∈ s, (0-a i) := by
    rw [← prod_mul_distrib]
    simp [mul_comm]
  have h₂ : (∑ i ∈ s, a i*mixWeight s a ρ i * ∏ j ∈ s.erase i, (0-a j)) =
      -(∑ i ∈ s, mixWeight s a ρ i) * ∏ i ∈ s, (0-a i) := by
    calc
      _ = ∑ i ∈ s, -(mixWeight s a ρ i * ∏ j ∈ s, (0-a j)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [← mul_prod_erase s (fun j => 0-a j) hi]
        ring
      _ = -(∑ i ∈ s, mixWeight s a ρ i * ∏ j ∈ s, (0-a j)) := by rw [sum_neg_distrib]
      _ = -(∑ i ∈ s, mixWeight s a ρ i) * ∏ i ∈ s, (0-a i) := by
        calc
          -(∑ i ∈ s, mixWeight s a ρ i * ∏ j ∈ s, (0-a j)) =
              (∑ i ∈ s, -mixWeight s a ρ i) * ∏ j ∈ s, (0-a j) := by
                rw [← sum_neg_distrib, sum_mul]
                refine sum_congr rfl fun i hi => ?_
                ring
          _ = -(∑ i ∈ s, mixWeight s a ρ i) * ∏ j ∈ s, (0-a j) := by rw [sum_neg_distrib]
  rw [h₁, h₂] at h
  have hprod : (∏ i ∈ s, (0-a i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (ha i hi).symm
  apply mul_right_cancel₀ hprod
  linear_combination h

end
end BCMacdonald.Ward

/-! Compare coefficients in (3) after clearing every denominator.
The numerator need not have the same support after scaling a node. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E}

def mixPivot (ρ w : Fin n → F) (d : Fin n →₀ ℕ) :=
  ∑ i, ((1-ρ i) * ∏ j ∈ Iio i, ρ j) * (w i ^ d i - 1)

theorem mixWeight_bound (hφ : Function.Injective φ) (ρ : Fin n → F) (i : Fin n) :
    MixLead φ (mixWeight univ (fun j => φ (X j)) (fun j => φ (C (ρ j))) i) 0
      ((1-ρ i) * ∏ j ∈ Iio i, ρ j) := by
  have hw : (∏ j ∈ univ.erase i, if j < i then ρ j else 1) = ∏ j ∈ Iio i, ρ j := by
    rw [← prod_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_erase, mem_univ, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.ne, trivial⟩,h⟩⟩
  rw [← hw, mixWeight]
  have hc := MixLead.const φ (1-ρ i)
  rw [map_sub, map_one, map_sub, map_one] at hc
  suffices hh : MixLead φ
      (∏ j ∈ univ.erase i, ((φ (X i) - φ (C (ρ j)) * φ (X j)) / (φ (X i)-φ (X j))))
      0 (∏ j ∈ univ.erase i, if j < i then ρ j else 1) by
    simpa only [zero_add] using hc.mul hh
  exact MixLead.prod fun j hj => mix_ratio_bound hφ (mem_erase.mp hj).1 (ρ j)

theorem mix_pivot_eq (hφ : Function.Injective φ) (ρ w : Fin n → F)
    (G : MvPolynomial (Fin n) F) (hG : G ≠ 0) (e : F)
    (h : φ (C e * G) = ∑ i, mixWeight univ (fun j => φ (X j)) (fun j => φ (C (ρ j))) i *
      φ (mixScale i (w i) G - G)) :
    e = mixPivot ρ w (ofLex (G.supDegree toLex)) := by
  let d := G.supDegree toLex
  let c := G.leadingCoeff toLex
  have hg : LexBound G d c := LexBound.of_leader rfl rfl
  have hc : c ≠ 0 := (leadingCoeff_eq_zero toLex.injective).not.mpr hG
  apply mul_right_cancel₀ hc
  refine MixLead.unique hφ ((hg.scale e).intoMix φ) ?_
  rw [h, mixPivot, sum_mul]
  refine MixLead.sum fun i _ => ?_
  have hi := (mixWeight_bound hφ ρ i).mul (((hg.mixScale i (w i)).minus hg).intoMix φ)
  rw [zero_add, show c * w i ^ ofLex d i - c = (w i ^ ofLex d i - 1)*c by ring,
    ← mul_assoc _ (w i ^ ofLex d i - 1) c] at hi
  exact hi

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [CommMonoid F] {n : ℕ}

def mixRho (h : ℕ) (u t : F) (i : Fin n) : F := if i.val < h then t else u

theorem mix_prefix (h : ℕ) (u t : F) (i : Fin n) :
    (∏ j ∈ Finset.Iio i, mixRho h u t j) = t^(min h i.val) * u^(i.val-h) := by
  have hrange (m : ℕ) :
      (∏ j ∈ Finset.range m, if j < h then t else u) = t^(min h m) * u^(m-h) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ, ih]
        by_cases hm : m < h
        · have hmin' : min h m = m := min_eq_right (by omega)
          have hsub : m+1-h = 0 := by omega
          have hsub' : m-h = 0 := by omega
          simp [hm, hmin', hsub, hsub', pow_succ, mul_comm]
        · have hm' : h ≤ m := by omega
          have hmin : min h (m+1) = h := min_eq_left (by omega)
          have hmin' : min h m = h := min_eq_left hm'
          have hsub : m+1-h = (m-h)+1 := by omega
          simp [hm, hmin, hmin', hsub, pow_succ, mul_comm, mul_left_comm]
  have hm := Fin.map_valEmbedding_Iio i
  calc
    _ = ∏ j ∈ (Finset.Iio i).map Fin.valEmbedding, (if j < h then t else u) := by
      simp only [mixRho]
      rw [Finset.prod_map]
      rfl
    _ = ∏ j ∈ Finset.range i.val, (if j < h then t else u) := by
      rw [hm, Nat.Iio_eq_range]
    _ = _ := hrange i.val

end
end BCMacdonald.Ward

/-! Compare just the coefficient of the first forbidden box. The candidate
rows and columns need not together form a Young diagram. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def mixCell (h : ℕ) (i : Fin n) (k : ℕ) : ℕ × ℕ :=
  if i.val < h then (i.val,k) else (h+k,i.val-h)

theorem mixCell_ne (h m : ℕ) (i : Fin (h+m)) (k : ℕ) :
    mixCell h i k ≠ (h,m) := by
  have hi := i.isLt
  unfold mixCell
  split <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem mix_block (u t : F) (h : ℕ) (i : Fin n) (d : ℕ) :
    ((1-mixRho h u t i) * ∏ j ∈ Iio i, mixRho h u t j) *
        ((mixRho h t u i)^d - 1) =
      (1-t)*(u-1) * ∑ k ∈ range d, u^(mixCell h i k).2 * t^(mixCell h i k).1 := by
  rw [mix_prefix]
  by_cases hi : i.val < h
  · simp only [mixRho, mixCell, if_pos hi, min_eq_right hi.le, Nat.sub_eq_zero_of_le hi.le,
      pow_zero, mul_one, ← sum_mul]
    rw [← geom_sum_mul u d]
    ring
  · have hi' := le_of_not_gt hi
    simp only [mixRho, mixCell, if_neg hi, min_eq_left hi', pow_add, ← mul_sum]
    rw [← geom_sum_mul t d]
    ring

theorem mixPivot_cells (q t : F) (h : ℕ) (d : Fin n →₀ ℕ) :
    mixPivot (mixRho h q⁻¹ t) (mixRho h t q⁻¹) d =
      (1-t)*(q⁻¹-1) * ∑ i, ∑ k ∈ range (d i), boxMon q t (boxPlus (mixCell h i k)) := by
  rw [mixPivot, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mix_block]
  simp [boxMon, boxPlus]

variable [Algebra ℚ F] {q t : F}

theorem mix_forbidden (ha : AlgebraicIndependent ℚ ![q,t])
    (hq : q ≠ 1) (ht : t ≠ 1) (h m : ℕ) (d : Fin (h+m) →₀ ℕ)
    (lam : ℕ → ℕ) (N : ℕ) (hcell : (h,m) ∈ diagramCells lam N) :
    vertexEigen q⁻¹ t lam N - 1 ≠ mixPivot (mixRho h q⁻¹ t) (mixRho h t q⁻¹) d := by
  intro he
  rw [vertexEigen_chi, add_sub_cancel_left, mixPivot_cells] at he
  have hn : (1-t)*(q⁻¹-1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr (by simpa using hq))
  obtain ⟨L,hL⟩ := boxMon_coeff ha (boxPlus (h,m))
  have hs := congrArg L (mul_left_cancel₀ hn he)
  simp only [boxChi, map_sum, hL, boxPlus_inj.eq_iff] at hs
  simp [hcell, mixCell_ne h m] at hs

end
end BCMacdonald.Ward

/-! The diagram of a mixed exponent need not be a partition. Its cells
remain distinct, so the existing support reflection test still applies. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {n : ℕ}

def mixCells (h : ℕ) (d : Fin n →₀ ℕ) : Finset (ℕ × ℕ) :=
  univ.biUnion fun i => (range (d i)).image (mixCell h i)

theorem mixCell_inj (h : ℕ) {i j : Fin n} {u v : ℕ} (he : mixCell h i u = mixCell h j v) :
    i = j ∧ u = v := by
  simp only [mixCell] at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> constructor <;> omega

theorem mixCells_sum {F : Type*} [Field F] (h : ℕ) (d : Fin n →₀ ℕ) (f : ℕ × ℕ → F) :
    ∑ x ∈ mixCells h d, f x = ∑ i, ∑ k ∈ range (d i), f (mixCell h i k) := by
  rw [mixCells, sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image (fun _ _ _ _ he => (mixCell_inj h he).2)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact hij (mixCell_inj h he.symm).1

def mixOrdered (h : ℕ) (d : Fin n →₀ ℕ) :=
  ∀ i j, i ≤ j → (i.val < h ↔ j.val < h) → d j ≤ d i

theorem mixCells_gap {h m I J : ℕ} (hI : h ≤ I) (hJ : m ≤ J)
    {d : Fin (h+m) →₀ ℕ} (hd : d ≠ 0) (ho : mixOrdered h d) :
    (mixCells h d).image boxPlus ≠ (mixCells h d).image (boxMinus I J) := by
  intro he
  have hr := (boxSupport_iff _ _ _).mp he
  have hz : ∃ i, 0 < d i := by
    by_contra! hz
    exact hd (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hz i))
  have gap (i : Fin (h+m)) (hi : 0 < d i) :
      ∃ (j : Fin (h+m)) (v : ℕ), v < d j ∧
        (mixCell h i 0).1 + (mixCell h j v).1 = I ∧
        (mixCell h i 0).2 + (mixCell h j v).2 = J := by
    have hm : mixCell h i 0 ∈ mixCells h d :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨0,mem_range.mpr hi,rfl⟩⟩
    obtain ⟨y,hy,h₁,h₂⟩ := hr _ hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact ⟨j,v,mem_range.mp hv,h₁,h₂⟩
  by_cases hx : ∃ i, i.val < h ∧ 0 < d i
  · obtain ⟨i,hi,hu⟩ := hx
    let l : Fin (h+m) := ⟨0,by omega⟩
    have hl : l.val = 0 := rfl
    obtain ⟨j,v,_,h₁,h₂⟩ := gap l (hu.trans_le (ho l i (by omega) (by omega)))
    simp only [mixCell, hl] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  · push Not at hx
    obtain ⟨i,hi⟩ := hz
    have hh : h ≤ i.val := le_of_not_gt fun hlt => hi.not_ge (hx _ hlt)
    let l : Fin (h+m) := ⟨h,by omega⟩
    have hl : l.val = h := rfl
    obtain ⟨j,v,hv,_,h₂⟩ := gap l (hi.trans_le (ho l i (by omega) (by omega)))
    have hj : ¬ j.val < h := fun hlt => by have := hx j hlt; omega
    simp only [mixCell, hl, lt_self_iff_false, if_false, if_neg hj] at h₂
    omega

end
end BCMacdonald.Ward

/-! The scalar in equation (6) is a difference of two ordinary
pivots. Compare supports after simultaneous inversion. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {q t : F} {n : ℕ}

def mixTheta (q t Ω : F) (h : ℕ) (d : Fin n →₀ ℕ) :=
  mixPivot (mixRho h q⁻¹ t) (mixRho h t q⁻¹) d -
    (t*Ω/q) * mixPivot (mixRho h q t⁻¹) (mixRho h t⁻¹ q) d

theorem mixPivot_sum (hq : q ≠ 0) (t : F) (h : ℕ) (d : Fin n →₀ ℕ) :
    mixPivot (mixRho h q⁻¹ t) (mixRho h t q⁻¹) d =
      boxFactor q t * ∑ x ∈ mixCells h d, (q^x.2 * (t⁻¹)^x.1)⁻¹ := by
  rw [mixPivot_cells, mixCells_sum]
  simp only [boxMon_plus]
  congr 1
  unfold boxFactor
  field_simp

theorem mixTheta_sum (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F) (h : ℕ) (d : Fin n →₀ ℕ) :
    mixTheta q t Ω h d = boxFactor q t *
      ((∑ x ∈ mixCells h d, (q^x.2 * (t⁻¹)^x.1)⁻¹) -
        Ω * ∑ x ∈ mixCells h d, q^x.2 * (t⁻¹)^x.1) := by
  have he := mixPivot_sum (inv_ne_zero hq) t⁻¹ h d
  simp only [inv_inv, inv_pow, mul_inv_rev] at he
  rw [mixTheta, mixPivot_sum hq, he, mul_sub]
  have hc : t*Ω/q * boxFactor q⁻¹ t⁻¹ = boxFactor q t * Ω := by
    unfold boxFactor
    field_simp
    ring
  rw [← mul_assoc (t*Ω/q), hc, mul_assoc (boxFactor q t) Ω]
  simp [mul_comm]

theorem mixTheta_ne [Algebra ℚ F] (ha : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) {h m I J : ℕ} (hI : h ≤ I) (hJ : m ≤ J)
    {d : Fin (h+m) →₀ ℕ} (hd : d ≠ 0) (ho : mixOrdered h d) :
    mixTheta q t ((q^J)⁻¹*t^I) h d ≠ 0 := by
  have hq : q ≠ 0 := ha.ne_zero 0
  have ht : t ≠ 0 := ha.ne_zero 1
  intro he
  rw [mixTheta_sum hq ht, mul_eq_zero, or_iff_right (boxFactor_ne hq hq1 ht1), sub_eq_zero] at he
  apply mixCells_gap hI hJ hd ho
  rw [← sum_support_eq (boxMon_independent ha), sum_image boxPlus_inj.injOn,
    sum_image (boxMinus_inj I J).injOn]
  simpa only [boxMon_plus, boxMon_minus hq ht, mul_sum] using he

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {q t : F} {n : ℕ}

theorem mixRho_ne (hq : q ≠ 0) (ht : t ≠ 0) (h : ℕ) (i : Fin n) :
    mixRho h q⁻¹ t i ≠ 0 := by
  rw [mixRho]
  split
  · exact ht
  · exact inv_ne_zero hq

theorem mixTheta_factor (hq : q ≠ 0) (t Ω x y : F) {r l : F} (hr : r ≠ 0) (hl : l ≠ 0) :
    (1-r)*l*(x-1) - t*Ω/q*((1-r⁻¹)*l⁻¹*(y-1)) =
      (1-r)*(l*(x-1)+t*Ω/(q*r*l)*(y-1)) := by
  field_simp
  ring

theorem mixTheta_formula (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F) (h : ℕ) (d : Fin n →₀ ℕ) :
    mixTheta q t Ω h d =
      ∑ i, (1-mixRho h q⁻¹ t i) *
        ((∏ j ∈ Iio i, mixRho h q⁻¹ t j) * ((mixRho h t q⁻¹ i)^d i - 1) +
        t*Ω / (q * mixRho h q⁻¹ t i * ∏ j ∈ Iio i, mixRho h q⁻¹ t j) *
          (((mixRho h t q⁻¹ i)^d i)⁻¹ - 1)) := by
  have he (j : Fin n) : mixRho h q t⁻¹ j = (mixRho h q⁻¹ t j)⁻¹ := by
    by_cases hj : j.val < h <;> simp [mixRho,hj]
  have hs (j : Fin n) : mixRho h t⁻¹ q j = (mixRho h t q⁻¹ j)⁻¹ := by
    by_cases hj : j.val < h <;> simp [mixRho,hj]
  rw [mixTheta,mixPivot,mixPivot,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := mixRho_ne hq ht h i
  have hl : (∏ j ∈ Iio i, mixRho h q⁻¹ t j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => mixRho_ne hq ht h j
  simp only [he, hs, inv_pow, prod_inv_distrib]
  exact mixTheta_factor hq t Ω _ _ hi hl

end
end BCMacdonald.Ward

/-! Regularity on the two one-variable lines. The specialization
parameter is 1. Only a pivot with nonzero specialized value is inverted. -/
namespace BCMacdonald.Pole
noncomputable section

variable {K : Type*} [Field K] {f g : Frac K} {a b : K}

theorem Regular.ne_zero (hf : Regular f a) (ha : a ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact ha (hf.unique regular_zero)

theorem Regular.inv (hf : Regular f a) (ha : a ≠ 0) : Regular f⁻¹ a⁻¹ := by
  have hn := hf.ne_zero ha
  obtain ⟨u,v,hv,he,hu⟩ := hf
  refine ⟨v,u,hu.symm ▸ mul_ne_zero ha hv,?_,?_⟩
  · rw [← he, inv_mul_cancel_left₀ hn]
  · rw [hu, inv_mul_cancel_left₀ ha]

theorem Regular.div (hf : Regular f a) (hg : Regular g b) (hb : b ≠ 0) :
    Regular (f/g) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

end
end BCMacdonald.Pole

namespace BCMacdonald.Ward
open Pole Grid Finset
noncomputable section

variable {K : Type*} [Field K] {q t : K} {Ω : Frac K} {z : K}

theorem mix_regular_base (x : K) : Regular (liftK x) x := by
  simpa only [liftK, RingHom.comp_apply, Polynomial.eval_C] using
    regular_incl (Polynomial.C x)

theorem mixTheta_regular (hq : q ≠ 0) (ht : t ≠ 0) (hΩ : Regular Ω z)
    (h : ℕ) {n : ℕ} (d : Fin n →₀ ℕ) :
    Regular (mixTheta (liftK q) (liftK t) Ω h d) (mixTheta q t z h d) := by
  have hq' := liftK.injective.ne hq
  have ht' := liftK.injective.ne ht
  rw [map_zero] at hq' ht'
  rw [mixTheta_sum hq' ht', mixTheta_sum hq ht]
  apply Regular.mul
  · simpa only [boxFactor,map_div₀,map_mul,map_sub,map_one] using mix_regular_base (boxFactor q t)
  apply Regular.sub
  · simpa only [map_sum,map_inv₀,map_mul,map_pow] using
      mix_regular_base (∑ x ∈ mixCells h d, (q^x.2 * (t⁻¹)^x.1)⁻¹)
  apply hΩ.mul
  simpa only [map_sum,map_inv₀,map_mul,map_pow] using
    mix_regular_base (∑ x ∈ mixCells h d, q^x.2 * (t⁻¹)^x.1)

end
end BCMacdonald.Ward
