import Mathlib.LinearAlgebra.Dual.Lemmas
import Proof.MixedAlphabet

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ] [CharZero F]
    {a : κ × Bool → F} {ρ : κ → F} {t : F}

theorem mix_spectrum (L : MixPairs a ρ t) (p : ℕ → F)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r =
      (∑ i, a i^r) - ∑ i, (pairRho ρ i*a i)^r)
    (k : ℤ) :
    (1-t)*spectrum p t (∏ i, ρ i) k =
      ∑ i, a i^k * mixWeight univ a (pairRho ρ) i := by
  match k with
  | .ofNat 0 =>
    have he := mix_zero univ a (pairRho ρ) L.inj.injOn fun i _ => L.node_ne i
    rw [pairRho_prod] at he
    simp only [spectrum, mul_div_cancel₀ _ (sub_ne_zero.mpr L.t1.symm)]
    simpa using he.symm
  | .ofNat (k+1) =>
    have he := mix_ratio univ a (pairRho ρ) L.inj.injOn p L.t1 h (k+1) (Nat.succ_pos _)
    simpa only [spectrum,ratioCoeff, if_neg (Nat.succ_ne_zero _), Int.ofNat_eq_natCast,
      zpow_natCast] using he
  | .negSucc k =>
    have ht1 : t⁻¹ ≠ 1 := by simpa using L.t1
    have hi : Function.Injective (fun i => (a i)⁻¹) := fun _ _ he => L.inj (inv_inj.mp he)
    have he := mix_ratio univ (fun j => (a j)⁻¹) (fun j => (pairRho ρ j)⁻¹)
      hi.injOn p ht1 (mix_origin_driver L p h) (k+1) (Nat.succ_pos _)
    rw [ratioCoeff, if_neg (Nat.succ_ne_zero _)] at he
    have hu : (1-t)*((∏ i, ρ i)^2/t * positiveW p t⁻¹ (k+1)) =
        -(∏ i, ρ i)^2 * ((1-t⁻¹) * positiveW p t⁻¹ (k+1)) := by
      field_simp [L.t0]
      ring
    rw [spectrum, hu, he, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mixWeight_inv univ a (pairRho ρ) (fun i _ => L.node_ne i)
      (fun i _ => L.rho_ne i.1) hj, pairRho_prod, zpow_negSucc, inv_pow]
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ] [CharZero F]
    {a : κ × Bool → F} {ρ : κ → F} {t : F}

theorem mix_corrected (L : MixPairs a ρ t) (p : ℕ → F)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r =
      (∑ i, a i^r) - ∑ i, (pairRho ρ i*a i)^r)
    (k : ℤ) :
    correctedMode p t (∏ i, ρ i) k =
      ∑ i, a i^k * (mixWeight univ a (pairRho ρ) i * a i^2 / (a i^2-t)) := by
  let U := fun k : ℤ =>
    ∑ i, a i^k * (mixWeight univ a (pairRho ρ) i * a i^2 / (a i^2-t))
  suffices hh : U = correctedMode p t (∏ i, ρ i) from (congrFun hh k).symm
  obtain ⟨hz,hm⟩ := mixZ_initial L
  apply correctedMode_unique _ L.t0
  · simpa [U] using hz
  · rw [← hm]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_neg, zpow_one]
    field_simp [L.node_ne i]
  · intro j
    rw [mix_spectrum L p h]
    unfold U
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_add₀ (L.node_ne i), zpow_ofNat]
    field_simp [sub_ne_zero.mpr (L.edge i)]

theorem mix_modeMap (L : MixPairs a ρ t) (p : ℕ → F)
    (h : ∀ r : ℕ, 0 < r → (1-t^r)*p r =
      (∑ i, a i^r) - ∑ i, (pairRho ρ i*a i)^r)
    (f : AddMonoidAlgebra F ℤ) :
    modeMap p t (∏ i, ρ i) f = ∑ i, laurentHom (a i) (L.node_ne i) f *
        (mixWeight univ a (pairRho ρ) i * a i^2 / (a i^2-t)) := by
  change correctedSum p t _ f = _
  simp only [correctedSum, Finsupp.sum, mix_corrected L p h, laurentHom_apply,
    laurentAt, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end
end BCMacdonald.Ward

/-! The two signs of the mixed-rank difference formula (5).
The denominator conditions concern the evaluation nodes, never CT. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F κ : Type*} [Field F] {q t : F}

theorem mixShift_eval (x : ℕ → F) (z : F) (hz : z ≠ 0) (q : F) (f : MvPolynomial ℕ F) :
    laurentHom z hz (shifted (powerInput x) (lc q * lp (-1)) (lc q⁻¹ * lp 1) f) =
      eval (mixShifted x q z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [shifted, eval₂Hom_C, laurentHom_lc, eval_C]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, shifted_X, map_add, map_add, laurentHom_deleted,
      eval_X, eval_X]
    simp [laurentHom_lp, laurentHom_lc, mixShifted, powerInput]

theorem mix_difference (hq : q ≠ 0) (x : ℕ → F) (z : F) (hz : z ≠ 0)
    (hne : z^2 ≠ q) (f : MvPolynomial ℕ F) :
    laurentHom z hz (differenceNumer hq (powerInput x) f) =
      (eval (mixShifted x q z) f - eval x f) * z^2 / (z^2-q) := by
  have he := congrArg (laurentHom z hz) (differenceNumer_spec hq (powerInput x) f)
  rw [map_mul, shiftDiff, map_sub, mixShift_eval, laurentHom_lc, poleFactor,
    map_sub, map_one, map_mul, laurentHom_lc, map_pow, laurentHom_lp, zpow_neg, zpow_one] at he
  simp only [powerInput] at he
  rw [← he]
  field_simp [sub_ne_zero.mpr hne]

def mixBoundary (q t b₀ b₁ b₂ b₃ z : F) :=
  ((z-b₀)*(z-b₁)*(z-b₂)*(z-b₃))/((z^2-t)*(z^2-q))

theorem mixBoundary_eq (q t b₀ b₁ b₂ b₃ z : F) (hz : z ≠ 0) :
    mixBoundary q t b₀ b₁ b₂ b₃ z =
      fourNumer b₀ b₁ b₂ b₃ z * z^2 * z^2 / ((z^2-t)*(z^2-q)) := by
  unfold mixBoundary fourNumer
  congr 1
  field_simp

variable [Fintype κ] [DecidableEq κ] [CharZero F] {a : κ × Bool → F} {ρ : κ → F}

theorem mix_operator (L : MixPairs a ρ t) (hq : q ≠ 0)
    (ht : ∀ r : ℕ, 0 < r → t^r ≠ 1) (hne : ∀ j, a j^2 ≠ q)
    (w : κ → F) (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    (b₀ b₁ b₂ b₃ : F) (f : MvPolynomial ℕ F) :
    eval (mixPoint a ρ t)
      (wardOperator hq t (∏ i, ρ i) (fourNumerL b₀ b₁ b₂ b₃) f) =
    ∑ j, mixWeight univ a (pairRho ρ) j * mixBoundary q t b₀ b₁ b₂ b₃ (a j) *
      (eval (mixPoint (mixChange a q j (w j.1)) ρ t) f - eval (mixPoint a ρ t) f) := by
  have hp (r : ℕ) (hr : 0 < r) : (1-t^r)*powerInput (mixPoint a ρ t) r =
      (∑ i, a i^r) - ∑ i, (pairRho ρ i*a i)^r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact mixPowers_driver univ a (pairRho ρ) t ht _ hr
  rw [eval_wardOperator, wardD, mix_modeMap L _ hp]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, laurentHom_four, mix_difference _ _ _ _ (hne j),
    mixChange_eval L hq ht j _ (hw j.1), mixBoundary_eq _ _ _ _ _ _ _ (L.node_ne j)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Filter Finset
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {a : κ × Bool → F} {ρ : κ → F} {q t : F}

omit [DecidableEq κ] in
theorem mixCurve_pair (hp : ∀ i, ρ i * (a (i,true)*a (i,false)) = t)
    {z : F} (hz : z ≠ 0) (i : κ) :
    ρ i * (mixCurve a z (i,true)*mixCurve a z (i,false)) = t := by
  rw [mixCurve, mixCurve, mul_mul_mul_comm, ← zpow_add₀ hz,
    show mixExp (i,true) + mixExp (i,false) = 0 by simp [mixExp],
    zpow_zero, mul_one, hp]

theorem CurveCoord.natPow {s : Set F} {f : F → F} (hf : CurveCoord s f) (n : ℕ) :
    CurveCoord s (fun z => f z^n) := by
  induction n with
  | zero => simpa using (curve_poly (s := s) (1 : Polynomial F))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem mixCurve_coord (a : κ × Bool → F) (ρ : κ → F) (t : F) (k : ℕ) :
    CurveCoord {z : F | z ≠ 0} (fun z => mixPoint (mixCurve a z) ρ t k) := by
  let S : Set F := {z | z ≠ 0}
  have hc (x : F) : CurveCoord S (fun _ => x) := by
    simpa using (curve_poly (s := S) (Polynomial.C x))
  have hz (n : ℤ) : CurveCoord S (fun z => z^n) := by
    cases n with
    | ofNat n =>
      have hx : CurveCoord S (fun z => z) := by
        simpa only [Polynomial.eval_X] using (curve_poly (s := S) (Polynomial.X : Polynomial F))
      simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hx.natPow n
    | negSucc n =>
      have he := curve_inv (s := S) (Polynomial.X^(n+1)) (fun z h =>
        by simpa using pow_ne_zero (n+1) (show z ≠ 0 from h))
      simpa only [Polynomial.eval_pow, Polynomial.eval_X, zpow_negSucc] using he
  unfold mixPoint mixPowers mixCurve
  generalize (univ : Finset (κ × Bool)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hc 0
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact ((hc _).mul (((hc (a j)).mul (hz (mixExp j))).natPow (k+1))).add ih

variable [Infinite F]

theorem mix_extend (ht : t ≠ 0) (h1 : t ≠ 1) (q : F) (f : MvPolynomial ℕ F)
    (hf : ∀ b, MixPairs b ρ t → (∀ j, b j^2 ≠ q) →
      MvPolynomial.eval (mixPoint b ρ t) f = 0)
    (hp : ∀ i, ρ i * (a (i,true)*a (i,false)) = t) :
    MvPolynomial.eval (mixPoint a ρ t) f = 0 := by
  have ha (j) : a j ≠ 0 := by
    intro hj
    apply ht
    rw [← hp j.1]
    rcases j with ⟨i,b⟩
    cases b <;> simp [hj]
  obtain ⟨p,d,hd⟩ := curve_eval (fun z => mixPoint (mixCurve a z) ρ t)
    (mixCurve_coord a ρ t) f
  dsimp only at hd
  have hz : ∀ᶠ z : F in cofinite, p.eval z = 0 := by
    filter_upwards [eventually_cofinite_ne 0, mix_curve_inj a ha,
      mix_curve_edge a ha t, mix_curve_edge a ha q] with z hn hi he hq
    have hL : MixPairs (mixCurve a z) ρ t := ⟨hi,mixCurve_pair hp hn,ht,h1,he⟩
    exact (hd z hn).2.trans (by rw [hf _ hL hq, mul_zero])
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    simp only [Polynomial.eval_zero]
    exact frequently_cofinite_iff_infinite.mp hz.frequently
  have h := hd 1 one_ne_zero
  have ha1 : mixCurve a 1 = a := by ext; simp [mixCurve]
  rw [he, Polynomial.eval_zero, ha1] at h
  exact (mul_eq_zero.mp h.2.symm).resolve_left h.1

end
end BCMacdonald.Ward

/-! Generic descent through any stable kernel. A prior sequence of
eliminations S may have changed the input. Requiring the construction
for every such S makes the eliminable vectors a submodule. -/
namespace BCMacdonald.Ward.DeletingOperator
noncomputable section

variable {F I M : Type*} [Field F] [Preorder I] [AddCommGroup M] [Module F M]
    {P : Module.Basis I F M} {D : M →ₗ[F] M} {wt : I → ℕ} {δ : I → F} {e : I}

structure Preserves (D : M →ₗ[F] M) (u : M) (W : Submodule F M) (S : M →ₗ[F] M) : Prop where
  fixed : S u = u
  comm : ∀ x, S (D x) = D (S x)
  stable : ∀ x ∈ W, S x ∈ W

variable {W : Submodule F M} {u : M} {S T : M →ₗ[F] M}

theorem Preserves.identity : Preserves D u W LinearMap.id :=
  ⟨rfl,fun _ => rfl,fun _ hx => hx⟩

theorem Preserves.comp (hT : Preserves D u W T) (hS : Preserves D u W S) :
    Preserves D u W (T.comp S) := by
  refine ⟨by rw [LinearMap.comp_apply, hS.fixed, hT.fixed], fun x => ?_,
    fun x hx => hT.stable _ (hS.stable x hx)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hS.comm, hT.comm]

theorem Preserves.step (hD : D u = 0) (hW : ∀ x ∈ W, D x ∈ W) (c : F) :
    Preserves D u W (LinearMap.id - c • D) := by
  constructor
  · simp [hD]
  · intro x
    simp
  · intro x hx
    exact W.sub_mem hx (W.smul_mem c (hW x hx))

def reducibleInputs (H : DeletingOperator P D wt δ e) (W : Submodule F M) : Submodule F M where
  carrier := {x | ∀ S, Preserves D (P e) W S →
    ∃ T, Preserves D (P e) W T ∧ T (S x) = H.functional x • P e}
  zero_mem' := fun _ _ => ⟨LinearMap.id, Preserves.identity, by simp⟩
  add_mem' := by
    intro x y hx hy S hS
    obtain ⟨T,hT,ht⟩ := hx S hS
    obtain ⟨U,hU,hu⟩ := hy (T.comp S) (hT.comp hS)
    refine ⟨U.comp T,hU.comp hT,?_⟩
    rw [LinearMap.comp_apply] at hu
    rw [map_add, map_add, map_add, LinearMap.comp_apply, LinearMap.comp_apply, ht, map_smul,
      hU.fixed, hu, add_smul]
  smul_mem' := by
    intro a x hx S hS
    obtain ⟨T,hT,ht⟩ := hx S hS
    exact ⟨T,hT,by simp only [map_smul,ht,smul_eq_mul,mul_smul]⟩

theorem reducible_basis (H : DeletingOperator P D wt δ e) (hW : ∀ x ∈ W, D x ∈ W) (i : I) :
    P i ∈ H.reducibleInputs W := by
  induction i using WellFounded.induction (measure wt).wf with
  | h i ih =>
    intro S hS
    by_cases hi : i = e
    · subst i
      exact ⟨LinearMap.id,Preserves.identity,by simp [hS.fixed,H.functional_spec.1]⟩
    have hl : D (P i) - δ i • P i ∈ H.reducibleInputs W := by
      refine (Submodule.span_le.mpr ?_ : Submodule.span F
        (P '' {j | j ≤ i ∧ wt j < wt i}) ≤ H.reducibleInputs W) (H.lower i)
      rintro _ ⟨j,hj,rfl⟩
      exact ih j hj.2
    have hx := (H.reducibleInputs W).smul_mem (-(δ i)⁻¹) hl
    have hm : P i - (δ i)⁻¹ • D (P i) ∈ H.reducibleInputs W := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ (H.ne i hi), neg_one_smul,
        neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hx
      exact hx
    obtain ⟨T,hT,ht⟩ := hm S hS
    refine ⟨T.comp (LinearMap.id - (δ i)⁻¹ • D),hT.comp (Preserves.step H.empty hW _),?_⟩
    rw [map_sub, map_smul, hS.comm, map_sub H.functional, map_smul H.functional,
      H.functional_spec.2, smul_zero, sub_zero] at ht
    exact ht

theorem descends (H : DeletingOperator P D wt δ e) (hW : ∀ x ∈ W, D x ∈ W)
    (hu : P e ∉ W) {x : M} (hx : x ∈ W) : H.functional x = 0 := by
  have ht : H.reducibleInputs W = ⊤ := by
    apply top_unique
    rw [← P.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (H.reducible_basis hW))
  have hg : x ∈ H.reducibleInputs W := ht.symm ▸ Submodule.mem_top
  obtain ⟨T,hT,he⟩ := hg LinearMap.id Preserves.identity
  have hy : H.functional x • P e ∈ W := he ▸ hT.stable x hx
  by_contra hn
  exact hu (by simpa [smul_smul,hn] using W.smul_mem (H.functional x)⁻¹ hy)

end
end BCMacdonald.Ward.DeletingOperator

/-! The kernel of the paired substitution is invariant before taking
any singular boundary limits. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    {a : κ × Bool → F} {ρ : κ → F} {q t : F}

omit [Fintype κ] in
theorem mixChange_pair (L : MixPairs a ρ t) (hq : q ≠ 0) (j : κ × Bool) (w : F)
    (hw : (ρ j.1 = t ∧ w = q⁻¹) ∨ (ρ j.1 = q⁻¹ ∧ w = t)) (i : κ) :
    ρ i * (mixChange a q j w (i,true) * mixChange a q j w (i,false)) = t := by
  have he : mixChange a q j w j * mixChange a q j w (mixOther j) =
      a j * a (mixOther j) := by
    rw [mixChange, Function.update_of_ne (mixOther_ne j).symm, Function.update_self,
      Function.update_self, ← mixChange_partner L hq j w hw]
    ring
  by_cases hi : i = j.1
  · subst i
    rcases j with ⟨k,b⟩
    cases b
    · simp only [mixOther, Bool.not_false] at he
      simp only
      rw [mul_comm (mixChange _ _ _ _ _), he, mul_comm (a _), L.pair]
    · simp only [mixOther, Bool.not_true] at he
      simp only
      rw [he, L.pair]
  · have hh (b : Bool) : mixChange a q j w (i,b) = a (i,b) := by
      have h₁ : (i,b) ≠ mixOther j := fun h => hi (congrArg Prod.fst h)
      have h₂ : (i,b) ≠ j := fun h => hi (congrArg Prod.fst h)
      rw [mixChange, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [hh, hh, L.pair]

def mixKernel (ρ : κ → F) (t : F) : Submodule F (MvPolynomial ℕ F) where
  carrier := {f | ∀ a : κ × Bool → F, (∀ i, ρ i * (a (i,true)*a (i,false)) = t) →
    eval (mixPoint a ρ t) f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha, add_zero]
  smul_mem' := fun c _ hx a ha => by rw [smul_eq_C_mul, map_mul, hx a ha, mul_zero]

omit [DecidableEq κ] in
theorem mixKernel_one (hρ : ∀ i, ρ i ≠ 0) (t : F) : 1 ∉ mixKernel ρ t := by
  let a := fun j : κ × Bool => if j.2 then 1 else t/ρ j.1
  have hp (i) : ρ i * (a (i,true)*a (i,false)) = t := by
    simp [a, mul_div_cancel₀ _ (hρ i)]
  intro he
  exact one_ne_zero ((map_one (eval (mixPoint a ρ t))).symm.trans (he a hp))

variable [CharZero F]

theorem mixKernel_stable (hq : q ≠ 0) (ht : t ≠ 0)
    (hu : ∀ r : ℕ, 0 < r → t^r ≠ 1)
    (w : κ → F) (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    (b₀ b₁ b₂ b₃ : F) (f : MvPolynomial ℕ F) (hf : f ∈ mixKernel ρ t) :
    wardOperator hq t (∏ i, ρ i) (fourNumerL b₀ b₁ b₂ b₃) f ∈ mixKernel ρ t := by
  intro a ha
  refine mix_extend ht (by simpa using hu 1 one_pos) q _ ?_ ha
  intro b L he
  rw [mix_operator L hq hu he w hw]
  refine sum_eq_zero fun j _ => ?_
  rw [hf _ (mixChange_pair L hq j _ (hw j.1)), hf b L.pair, sub_zero, mul_zero]

end
end BCMacdonald.Ward

/-! Generic descent, page 3 of the mixed-hook note. At this stage
Ω is outside the ground subfield, so the nonempty diagonals are units. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F κ : Type*} [Field F] [CharZero F] [Fintype κ]
    {ρ : κ → F} {q t : F} {K : Subfield F} {b : Fin 4 → F}

theorem mix_descend (ha : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t (∏ i, ρ i) b ∉ K)
    (w : κ → F) (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    {L : MvPolynomial ℕ F →ₗ[F] F} (hL : tupleSolution q t (∏ i, ρ i) b L)
    {f : MvPolynomial ℕ F} (hf : f ∈ mixKernel ρ t) :
    L f = 0 := by
  classical
  have hq : q ≠ 0 := ha.ne_zero 0
  have ht : t ≠ 0 := ha.ne_zero 1
  have hu : ∀ r : ℕ, 0 < r → t^r ≠ 1 :=
    fun r hr => (sub_ne_zero.mp (trans_units (ha.transcendental 1) r hr)).symm
  have hq1 : q ≠ 1 := trans_ne_one (ha.transcendental 0)
  have ht1 : t ≠ 1 := trans_ne_one (ha.transcendental 1)
  have hρ (i) : ρ i ≠ 0 := by
    rcases hw i with h|h
    · exact h.1.symm ▸ ht
    · rw [h.1]; exact inv_ne_zero hq
  have hd (i : ColShape) (hi : i ≠ 0) :
      boxEigen q t (tupleOmega t (∏ j, ρ j) b) i.row i.size ≠ 0 :=
    boxEigen_generic ha hq1 ht1 hqK htK ho ⟨_,i.origin hi⟩
  obtain ⟨h0,A,B⟩ := monicP_records ha
  have he := rows_determine hq ht ht1 (∏ j, ρ j) (b 0) (b 1) (b 2) (b 3)
    A B h0 hd L hL.1 hL.2
  rw [he]
  refine DeletingOperator.descends _ (mixKernel_stable hq ht hu w hw _ _ _ _) ?_ hf
  rw [h0]
  exact mixKernel_one hρ t

theorem mix_descend_const (ha : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (ho : tupleOmega t (∏ i, ρ i) b ∉ K)
    (w : κ → F) (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    {L : MvPolynomial ℕ F →ₗ[F] F} (hL : tupleSolution q t (∏ i, ρ i) b L)
    (f : MvPolynomial ℕ F) (c : F)
    (hf : ∀ a : κ × Bool → F, (∀ i, ρ i * (a (i,true)*a (i,false)) = t) →
      eval (mixPoint a ρ t) f = c) : L f = c := by
  have hg : f - C c ∈ mixKernel ρ t := by
    intro a hp
    rw [map_sub, hf _ hp, eval_C, sub_self]
  have he := mix_descend ha hqK htK ho w hw hL hg
  rw [map_sub, ← mul_one (C c), ← smul_eq_C_mul, map_smul, hL.1, smul_eq_mul, mul_one] at he
  exact sub_eq_zero.mp he

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t : F} {h m : ℕ}

def mixPaired (q t : F) (x : Fin h → F) (y : Fin m → F) :=
  mixAlphabet q t (Fin.append x (fun i => (x i)⁻¹))
    (Fin.append y (fun j => t/(q*y j)))

theorem mix_reconstruct (hq : q ≠ 0) (ht : t ≠ 0) (hu : Kernel.UnitsAt t)
    (h m : ℕ) (a : Fin (h+m) × Bool → F)
    (ha : ∀ i, mixRho h q⁻¹ t i * (a (i,true) * a (i,false)) = t) :
    ∃ (x : Fin h → F) (y : Fin m → F), (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
      mixPoint a (mixRho h q⁻¹ t) t = mixPaired q t x y := by
  have hn (i) : a (i,true) ≠ 0 := by
    intro hz
    exact ht (by rw [← ha i,hz,zero_mul,mul_zero])
  have hl : mixLeft h m a false = fun i => (mixLeft h m a true i)⁻¹ := by
    funext i
    have hi := ha (Fin.castAdd m i)
    rw [mixRho, if_pos (show (Fin.castAdd m i).val < h from i.isLt)] at hi
    have he := mul_left_cancel₀ ht (hi.trans (mul_one t).symm)
    exact (inv_eq_of_mul_eq_one_right he).symm
  have hr : mixRight h m a q false = fun i => t/(q*mixRight h m a q true i) := by
    funext i
    have hi := ha (Fin.natAdd h i)
    rw [mixRho, if_neg (by simp)] at hi
    rw [mixRight,mixRight,mul_div_cancel₀ _ hq,eq_div_iff (hn _),← hi]
    ring
  exact ⟨mixLeft h m a true,mixRight h m a q true,fun i => hn _,fun j => div_ne_zero (hn _) hq,
    by rw [mix_double hq hu h m,hl,hr]; rfl⟩

variable [CharZero F] {K : Subfield F} {b : Fin 4 → F}

theorem mixed_rank_descent (ha : AlgebraicIndependent ℚ ![q,t])
    (hqK : q ∈ K) (htK : t ∈ K) (h m : ℕ) (ho : tupleOmega t (t^h*(q⁻¹)^m) b ∉ K)
    {L : MvPolynomial ℕ F →ₗ[F] F} (hL : tupleSolution q t (t^h*(q⁻¹)^m) b L)
    (f : MvPolynomial ℕ F) (c : F)
    (hf : ∀ (x : Fin h → F) (y : Fin m → F), (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
      eval (mixPaired q t x y) f = c) : L f = c := by
  rw [← mixRank_prod h m] at ho hL
  have hw (i : Fin (h+m)) :
      (mixRho h q⁻¹ t i = t ∧ mixRho h t q⁻¹ i = q⁻¹) ∨
      (mixRho h q⁻¹ t i = q⁻¹ ∧ mixRho h t q⁻¹ i = t) := by
    by_cases hj : i.val < h <;> simp [mixRho,hj]
  refine mix_descend_const ha hqK htK ho _ hw hL f c ?_
  intro a hp
  obtain ⟨x,y,hx,hy,he⟩ := mix_reconstruct (q := q) (t := t) (ha.ne_zero 0) (ha.ne_zero 1)
    (trans_units (ha.transcendental 1)) h m a hp
  rw [he]
  exact hf x y hx hy

end
end BCMacdonald.Ward

/-! Regularity induction from page 4. The hypotheses isolate the remaining
paired leading-term calculation and the compatibility of specialization
with the image. No division by a leading coefficient is used. -/
namespace BCMacdonald.Ward
open Pole Grid
noncomputable section

variable {K M : Type*} [Field K] [AddCommGroup M] [Module (Frac K) M]
    {q t : K} {Ω : Frac K} {h m I J : ℕ}

theorem mix_regular_induction [Algebra ℚ K] (ha : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) (hI : h ≤ I) (hJ : m ≤ J)
    (hΩ : Regular Ω ((q^J)⁻¹*t^I))
    (L : M →ₗ[Frac K] Frac K) (D : M →ₗ[Frac K] M) (hD : ∀ f, L (D f) = 0)
    (good vanishes : M → Prop) (lead : M → Lex (Fin (h+m) →₀ ℕ))
    (hbase : ∀ f, good f → ofLex (lead f) = 0 →
      ∃ v, Regular (L f) v ∧ (vanishes f → v = 0))
    (hstep : ∀ f, good f → ofLex (lead f) ≠ 0 →
      mixOrdered h (ofLex (lead f)) ∧
        let θ := mixTheta (liftK q) (liftK t) Ω h (ofLex (lead f))
        let g := D f - θ • f
        good g ∧ lead g < lead f ∧ (vanishes f → vanishes g))
    (f : M) (hf : good f) : ∃ v, Regular (L f) v ∧ (vanishes f → v = 0) := by
  induction f using WellFounded.induction (InvImage.wf lead wellFounded_lt) with
  | h f ih =>
    by_cases hz : ofLex (lead f) = 0
    · exact hbase f hf hz
    obtain ⟨ho,hg,hl,hv⟩ := hstep f hf hz
    let θ := mixTheta (liftK q) (liftK t) Ω h (ofLex (lead f))
    let θ₀ := mixTheta q t ((q^J)⁻¹*t^I) h (ofLex (lead f))
    let g := D f - θ • f
    have hr : Regular θ θ₀ := mixTheta_regular (q := q) (t := t) (ha.ne_zero 0)
      (ha.ne_zero 1) hΩ h _
    have hn : θ₀ ≠ 0 := mixTheta_ne ha hq1 ht1 hI hJ hz ho
    obtain ⟨v,hu,hw⟩ := ih g hl hg
    have he : L f = -L g / θ := by
      rw [eq_div_iff (hr.ne_zero hn)]
      unfold g
      rw [map_sub, hD, map_smul, smul_eq_mul, zero_sub, neg_neg, mul_comm]
    exact ⟨-v/θ₀,he.symm ▸ (hu.neg.div hr hn),fun hy => by rw [hw (hv hy), neg_zero, zero_div]⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward

theorem mix_submodule_test {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : Submodule K M) (x : M) (h : ∀ L : M →ₗ[K] K, (∀ y ∈ W, L y = 0) → L x = 0) :
    x ∈ W := by
  by_contra hx
  let Q := W.mkQ
  have hxQ : Q x ≠ 0 := by
    intro hz
    apply hx
    change (Submodule.Quotient.mk x : M ⧸ W) = 0 at hz
    exact (Submodule.Quotient.mk_eq_zero W).mp hz
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hxQ
  have hgx : g (Q x) ≠ (0 : K) := hg
  let L : M →ₗ[K] K := g.comp Q
  have hL : ∀ y ∈ W, L y = 0 := by
    intro y hy
    have hqy : Q y = 0 := by
      change (Submodule.Quotient.mk y : M ⧸ W) = 0
      exact (Submodule.Quotient.mk_eq_zero W).mpr hy
    simp [L, hqy]
  exact hgx (h L hL)

end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

theorem mix_project_eval {K F : Type*} [Field K] [Field F] [Algebra K F]
    (L : F →ₗ[K] K) (f : MvPolynomial ℕ F) :
    ∃ g : MvPolynomial ℕ K, ∀ x : ℕ → K,
      L (MvPolynomial.eval (algebraMap K F ∘ x) f) = MvPolynomial.eval x g := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
      exact ⟨C (L c), fun x => by simp⟩
  | add p q hp hq =>
      obtain ⟨g, hg⟩ := hp
      obtain ⟨h, hh⟩ := hq
      refine ⟨g+h, fun x => ?_⟩
      simp only [map_add, hg, hh]
  | mul_X p i hp =>
      obtain ⟨g, hg⟩ := hp
      refine ⟨g * X i, fun x => ?_⟩
      rw [eval_mul, eval_X]
      calc
        L (eval (algebraMap K F ∘ x) p * algebraMap K F (x i)) =
            L (algebraMap K F (x i) * eval (algebraMap K F ∘ x) p) := by rw [mul_comm]
        _ = L ((x i) • eval (algebraMap K F ∘ x) p) := by
          rw [← Algebra.smul_def]
        _ = x i • L (eval (algebraMap K F ∘ x) p) := map_smul L _ _
        _ = eval x g * x i := by rw [hg, smul_eq_mul]; exact mul_comm _ _
        _ = eval x (g * X i) := by rw [eval_mul, eval_X]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

theorem mix_extend_space {K E κ : Type*} [Field K] [Field E] [Algebra K E]
    [Infinite K] [Fintype κ] [DecidableEq κ]
    {a : κ × Bool → K} {ρ : κ → K} {t : K}
    (ht : t ≠ 0) (h1 : t ≠ 1) (q : K) (W : Submodule K E)
    (f : MvPolynomial ℕ E)
    (hf : ∀ b, MixPairs b ρ t → (∀ j, b j^2 ≠ q) →
      MvPolynomial.eval (algebraMap K E ∘ mixPoint b ρ t) f ∈ W)
    (hp : ∀ i, ρ i * (a (i,true)*a (i,false)) = t) :
    MvPolynomial.eval (algebraMap K E ∘ mixPoint a ρ t) f ∈ W := by
  apply mix_submodule_test W _
  intro L hL
  obtain ⟨g,hg⟩ := mix_project_eval L f
  have hzero : ∀ b, MixPairs b ρ t → (∀ j, b j^2 ≠ q) →
      MvPolynomial.eval (mixPoint b ρ t) g = 0 := by
    intro b hb hq
    rw [← hg]
    exact hL _ (hf b hb hq)
  have hext := mix_extend ht h1 q g hzero hp
  rw [hg (mixPoint a ρ t)]
  exact hext

end
end BCMacdonald.Ward
