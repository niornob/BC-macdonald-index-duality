import Mathlib.Algebra.MvPolynomial.Rename
import Proof.MixedOperators

/-! The mixed action over a node field, on the polynomial in the
pair sums, before taking leading coefficients. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
    {q t : F} {ρ w : Fin n → F} {a : Fin n × Bool → E}

def mixOp (hq : q ≠ 0) (t : F) (ρ : Fin n → F) (b : Fin 4 → F) :=
  wardOperator hq t (∏ i, ρ i) (fourNumerL (b 0) (b 1) (b 2) (b 3))

theorem mixOp_map (ψ : F →+* E) (hq : q ≠ 0) (hq' : ψ q ≠ 0) (ht : t ≠ 0)
    (h1 : t ≠ 1) (ρ : Fin n → F) (b : Fin 4 → F) (f : MvPolynomial ℕ F) :
    MvPolynomial.map ψ (mixOp hq t ρ b f) =
      mixOp hq' (ψ t) (ψ ∘ ρ) (ψ ∘ b) (MvPolynomial.map ψ f) := by
  rw [mixOp, mixOp, map_wardOperator ψ hq hq' ht h1]
  simp only [map_prod, fourNumerL, map_mul, map_one, map_sub, changeL_lc, changeL_lp,
    Function.comp_apply]

theorem mixOp_image (ψ : F →+* E) (hq : q ≠ 0) (ht : t ≠ 0)
    (hu : ∀ r : ℕ, 0 < r → t^r ≠ 1) (hρ : ∀ i, ρ i ≠ 0)
    (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    (L : MixPairs a (ψ ∘ ρ) (ψ t)) (hne : ∀ j, a j^2 ≠ ψ q)
    (b : Fin 4 → F) (f : MvPolynomial ℕ F) :
    eval₂Hom ψ (mixCoord a) (mixY ρ t (mixOp hq t ρ b f)) =
      ∑ j, mixWeight univ a (pairRho (ψ ∘ ρ)) j *
        mixBoundary (ψ q) (ψ t) (ψ (b 0)) (ψ (b 1)) (ψ (b 2)) (ψ (b 3)) (a j) *
        (eval₂Hom ψ (mixCoord (mixChange a (ψ q) j (ψ (w j.1)))) (mixY ρ t f) -
          eval₂Hom ψ (mixCoord a) (mixY ρ t f)) := by
  have hq' := (map_ne_zero_iff _ ψ.injective).mpr hq
  have hu' (k : ℕ) (hk : 0 < k) : ψ t ^ k ≠ 1 := by
    rw [← map_pow, ← map_one ψ]
    exact ψ.injective.ne (hu k hk)
  have hw' (i) : ((ψ ∘ ρ) i = ψ t ∧ (ψ ∘ w) i = (ψ q)⁻¹) ∨
      ((ψ ∘ ρ) i = (ψ q)⁻¹ ∧ (ψ ∘ w) i = ψ t) := by
    simpa only [Function.comp_apply, ← map_inv₀, ψ.injective.eq_iff] using hw i
  rw [mixY_eval ψ ρ t hρ a L.pair, mixOp_map ψ hq hq' ht (by simpa using hu 1 one_pos),
    mixOp, mix_operator L hq' hu' hne (ψ ∘ w) hw']
  refine sum_congr rfl fun j _ => ?_
  rw [← mixY_eval ψ ρ t hρ _ (mixChange_pair L hq' j _ (hw' j.1)),
    ← mixY_eval ψ ρ t hρ a L.pair]
  rfl

end
end BCMacdonald.Ward

/-! Extract the paired symbol in the rational node field. Both signs are
taken at a fixed polynomial degree even if the top coefficient cancels. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {c ρ w : Fin n → F} {q t : F}

def mixCoeff (q t : F) (ρ w : Fin n → F) (b : Fin 4 → F) (d : Fin n →₀ ℕ)
    (j : Fin n × Bool) :=
  ((1-ρ j.1) * ∏ k, if mixAhead j k then ρ k.1 else 1) *
    (if j.2 then 1 else (∏ l,b l)/(t*q)) * ((mixAction (w j.1) j.2)^(d j.1) - 1)

theorem mixCoeff_pair (hq : q ≠ 0) (ht : t ≠ 0) {r l : F} (hr : r ≠ 0) (hl : l ≠ 0)
    (T B x : F) :
    (1-r)*l*1*(x-1) + (1-r)*(T^2/(r*l))*(B/(t*q))*(x⁻¹-1) =
      (1-r)*(l*(x-1)+t*(T^2*B/t^2)/(q*r*l)*(x⁻¹-1)) := by
  field_simp

theorem mixCoeff_sum (hq : q ≠ 0) (ht : t ≠ 0) (h : ℕ) (b : Fin 4 → F) (d : Fin n →₀ ℕ) :
    (∑ j, mixCoeff q t (mixRho h q⁻¹ t) (mixRho h t q⁻¹) b d j) =
      mixTheta q t (tupleOmega t (∏ i : Fin n, mixRho h q⁻¹ t i) b) h d := by
  have hρ : ∀ i : Fin n, mixRho h q⁻¹ t i ≠ 0 := mixRho_ne hq ht h
  rw [Fintype.sum_prod_type, mixTheta_formula hq ht, tupleOmega_prod]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, mixCoeff, mixAhead_pos, mixAhead_neg _ hρ, mixAction,
    Bool.false_eq_true, if_true, if_false, inv_pow]
  exact mixCoeff_pair hq ht (hρ i) (prod_ne_zero_iff.mpr fun j _ => hρ j) _ _ _

theorem mixNode_boundary (hφ : Function.Injective φ) (c : Fin n → F)
    (hq : q ≠ 0) (ht : t ≠ 0) (b : Fin 4 → F) (j : Fin n × Bool) :
    MixLead φ (mixBoundary (mixBase φ q) (mixBase φ t)
      (mixBase φ (b 0)) (mixBase φ (b 1)) (mixBase φ (b 2)) (mixBase φ (b 3))
      (mixNode φ c j)) 0 (if j.2 then 1 else (∏ l,b l)/(t*q)) := by
  rcases j with ⟨i,v⟩
  cases v
  · exact mixBoundary_small hφ hq ht (mix_partner_small hφ c i) b
  · exact mixBoundary_large hφ (mix_X_ne hφ i) (mix_inv_small hφ i) _ _ b

variable [CharZero F] [CharZero E]

theorem mixOp_symbol (hφ : Function.Injective φ) (hq : q ≠ 0) (ht : t ≠ 0)
    (hu : ∀ r : ℕ, 0 < r → t^r ≠ 1) (hρ : ∀ i, ρ i ≠ 0)
    (hw : ∀ i, (ρ i = t ∧ w i = q⁻¹) ∨ (ρ i = q⁻¹ ∧ w i = t))
    (b : Fin 4 → F) (f : MvPolynomial ℕ F) {d : Lex (Fin n →₀ ℕ)} {z : F}
    (hf : LexBound (mixY ρ t f) d z) :
    LexBound (mixY ρ t (mixOp hq t ρ b f)) d ((∑ j, mixCoeff q t ρ w b (ofLex d) j) * z) := by
  let c := fun i => t/ρ i
  have hc : ∀ i, c i ≠ 0 := fun i => div_ne_zero ht (hρ i)
  have L := mixNode_pairs hφ ht (by simpa using hu 1 one_pos) hρ
  apply mix_eval_reflect hφ (mixCoord_lead hφ c)
  rw [mixOp_image (mixBase φ) hq ht hu hρ hw L (mixNode_edge hφ c hq), sum_mul]
  refine MixLead.sum fun j _ => ?_
  have hg := mix_eval_bound (w := 1) (mixCoord_lead hφ c) hf
  rw [mixW_one,mul_one] at hg
  have hs := mix_eval_bound (mixCoord_changed hφ L hq j _ (hw j.1)) hf
  rw [mixW_update] at hs
  have h := ((mixNode_weight hφ hc ρ j).times (mixNode_boundary hφ c hq ht b j)).times
    (hs.sub hg)
  rw [mixCoeff, mul_assoc _ (_ - 1) z, sub_mul _ 1 z, one_mul, mul_comm _ z]
  exact h

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {q t : F}

omit [CharZero F] in
theorem mixRho_choices (q t : F) (h : ℕ) (i : Fin n) :
    (mixRho h q⁻¹ t i = t ∧ mixRho h t q⁻¹ i = q⁻¹) ∨
    (mixRho h q⁻¹ t i = q⁻¹ ∧ mixRho h t q⁻¹ i = t) := by
  by_cases hj : i.val < h <;> simp [mixRho,hj]

theorem mixOp_bound (hq : q ≠ 0) (ht : t ≠ 0) (hu : ∀ r : ℕ, 0 < r → t^r ≠ 1)
    (h : ℕ) (b : Fin 4 → F) (f : MvPolynomial ℕ F) {d : Lex (Fin n →₀ ℕ)} {z : F}
    (hf : LexBound (mixY (mixRho h q⁻¹ t) t f) d z) :
    LexBound (mixY (mixRho h q⁻¹ t) t (mixOp hq t (n := n) (mixRho h q⁻¹ t) b f)) d
      (mixTheta q t (tupleOmega t (∏ i : Fin n, mixRho h q⁻¹ t i) b) h (ofLex d) * z) := by
  let R := MvPolynomial (Fin n) F
  let φ := algebraMap R (FractionRing R)
  have hi : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  rw [← mixCoeff_sum hq ht]
  exact mixOp_symbol hi hq ht hu (mixRho_ne hq ht h) (mixRho_choices q t h) b f hf

omit [CharZero F] in
theorem mixBound_strict {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)}
    (hp : LexBound p d 0) (hd : ofLex d ≠ 0) : p.supDegree toLex < d := by
  refine hp.1.eq_or_lt.resolve_left fun he => ?_
  have h0 := hp.2
  rw [← he, ← leadingCoeff_toLex, leadingCoeff_eq_zero toLex.injective] at h0
  rw [← he, h0, supDegree_zero, Finsupp.bot_eq_zero] at hd
  exact hd rfl

def mixYLead (ρ : Fin n → F) (t : F) (f : MvPolynomial ℕ F) :=
  (mixY ρ t f).supDegree toLex

theorem mixOp_drop (hq : q ≠ 0) (ht : t ≠ 0) (hu : ∀ r : ℕ, 0 < r → t^r ≠ 1)
    (h : ℕ) (b : Fin 4 → F) (f : MvPolynomial ℕ F)
    (hd : ofLex (mixYLead (n := n) (mixRho h q⁻¹ t) t f) ≠ 0) :
    let ρ := (mixRho h q⁻¹ t : Fin n → F)
    let d := mixYLead ρ t f
    let θ := mixTheta q t (tupleOmega t (∏ i, ρ i) b) h (ofLex d)
    mixYLead ρ t (mixOp hq t ρ b f - θ • f) < d := by
  intro ρ d θ
  have hf : LexBound (mixY ρ t f) d ((mixY ρ t f).leadingCoeff toLex) :=
    LexBound.of_leader rfl rfl
  have hl := (mixOp_bound hq ht hu h b f hf).minus (hf.scale θ)
  change LexBound _ d (θ * _ - θ * _) at hl
  rw [sub_self] at hl
  rw [mixYLead, map_sub, map_smul, smul_eq_C_mul]
  exact mixBound_strict hl hd

end
end BCMacdonald.Ward

/-! The operator preserves regular values and zero specializations.
A shift may collide with another node. The argument for the input uses
all paired points, while the formula for the output needs only separated points. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}

theorem mixRho_lift (h : ℕ) (q t : K) :
    liftK ∘ (mixRho h q⁻¹ t : Fin n → K) = mixRho h (liftK q)⁻¹ (liftK t) := by
  funext i
  by_cases hi : i.val < h <;> simp [mixRho,hi]

theorem mixGood.op [CharZero K] (ha : AlgebraicIndependent ℚ ![q,t])
    (hq' : liftK q ≠ 0) (h : ℕ) (hb : ∀ i, Regular (b i) (b₀ i))
    (hf : mixGood (n := n) (mixRho h q⁻¹ t) t z f) :
    mixGood (n := n) (mixRho h q⁻¹ t) t z
      (mixOp hq' (liftK t) (n := n) (mixRho h (liftK q)⁻¹ (liftK t)) b f) := by
  let ρ := (mixRho h q⁻¹ t : Fin n → K)
  let w := (mixRho h t q⁻¹ : Fin n → K)
  have hq : q ≠ 0 := ha.ne_zero 0
  have ha' := independent_field_map liftK ha
  have hu' : ∀ r : ℕ, 0 < r → (liftK t)^r ≠ 1 :=
    fun r hr => (sub_ne_zero.mp (trans_units (ha'.transcendental 1) r hr)).symm
  have hi := (liftK (K := K)).injective
  have hw (i : Fin n) : ((liftK ∘ ρ) i = liftK t ∧ liftK (w i) = (liftK q)⁻¹) ∨
      ((liftK ∘ ρ) i = (liftK q)⁻¹ ∧ liftK (w i) = liftK t) := by
    simpa only [Function.comp_apply, ← map_inv₀, hi.eq_iff] using
      (mixRho_choices q t h i)
  apply mixGood_extend (show t ≠ 0 from ha.ne_zero 1) (trans_ne_one (ha.transcendental 1)) q
  intro a L hne
  have he (j) : (liftK ∘ a) j ^ 2 ≠ liftK q := by
    rw [Function.comp_apply, ← map_pow]
    exact hi.ne (hne j)
  rw [map_mixPoint, mixOp, ← mixRho_lift, mix_operator (L.map liftK) hq' hu' he (liftK ∘ w) hw]
  apply Submodule.sum_mem
  intro j _
  apply mixReg_mul
  · rw [← map_mixWeight]
    exact mixReg_mul ⟨_,mix_regular_base _,by simp⟩ (mixBoundary_regular hb (L.edge j) (hne j))
  · have hs := hf _ (mixChange_pair L hq j _ (mixRho_choices q t h j.1))
    have hu := hf a L.pair
    rw [map_mixPoint, map_mixChange] at hs
    rw [map_mixPoint] at hu
    exact (mixRegSpace K z).sub_mem hs hu

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

theorem mix_ordered_of_swap {F : Type*} [Field F] {n : ℕ} (h : ℕ)
    (p : MvPolynomial (Fin n) F)
    (hp : ∀ i j : Fin n, (i.val < h ↔ j.val < h) →
      MvPolynomial.rename (Equiv.swap i j) p = p) :
    mixOrdered h (ofLex (p.supDegree toLex)) := by
  classical
  obtain rfl | h0 := eq_or_ne p 0
  · rw [mixOrdered, supDegree_zero, Finsupp.bot_eq_zero]
    exact fun _ _ _ _ => le_rfl
  rw [mixOrdered]
  intro i j hij hseg
  by_contra! hlt
  let d := ofLex (p.supDegree toLex)
  have hd0 : coeff d p ≠ 0 := by
    have hlead : leadingCoeff toLex p ≠ 0 :=
      (leadingCoeff_eq_zero toLex.injective).not.mpr h0
    simpa [d, leadingCoeff_toLex] using hlead
  have hsym : rename (Equiv.swap i j) p = p := hp i j hseg
  have hnew : coeff (d.mapDomain (Equiv.swap i j)) p ≠ 0 := by
    rw [← hsym, coeff_rename_mapDomain _ (Equiv.injective _)]
    exact hd0
  have hle : toLex (d.mapDomain (Equiv.swap i j)) ≤ p.supDegree toLex :=
    Finset.le_sup (mem_support_iff.mpr hnew)
  have hltlex : toLex d < toLex (d.mapDomain (Equiv.swap i j)) := by
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      dsimp only [Pi.toLex_apply, ofLex_toLex]
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      rw [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans_le hij).ne]
    · dsimp only [Pi.toLex_apply, ofLex_toLex]
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      exact hlt
  have hle' : toLex (d.mapDomain (Equiv.swap i j)) ≤ toLex d := by
    simpa [d] using hle
  exact (not_lt_of_ge hle') hltlex

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

theorem mixY_ordered (h : ℕ) (u v t : F) (f : MvPolynomial ℕ F) :
    mixOrdered h (ofLex ((mixY (n := n) (mixRho h u v) t f).supDegree toLex)) := by
  apply mix_ordered_of_swap h (mixY (mixRho h u v) t f)
  intro i j hseg
  apply mixY_perm (ρ := mixRho h u v) (t := t) (e := Equiv.swap i j) (f := f)
  intro k
  by_cases hki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    simp [mixRho, hseg]
  by_cases hkj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    simp [mixRho, hseg]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem mixY_const (ρ : Fin n → F) (t : F) (hρ : ∀ i, ρ i ≠ 0)
    (f : MvPolynomial ℕ F) (hd : ofLex ((mixY ρ t f).supDegree toLex) = 0) :
    ∃ c : F, ∀ a : Fin n × Bool → F,
      (∀ i, ρ i * (a (i,true)*a (i,false)) = t) →
        eval (mixPoint a ρ t) f = c := by
  let p := mixY ρ t f
  have hsup : p.supDegree toLex = toLex (0 : Fin n →₀ ℕ) := by
    have := congrArg toLex hd
    simpa [p] using this
  have hsupport : ∀ d ∈ p.support, d = 0 := by
    intro d hmem
    have hle : toLex d ≤ p.supDegree toLex := Finset.le_sup hmem
    rw [hsup] at hle
    have h0 : toLex (0 : Fin n →₀ ℕ) ≤ toLex d :=
      Finsupp.toLex_monotone (fun i => Nat.zero_le (d i))
    apply toLex.injective
    exact le_antisymm hle h0
  have hp : p = C (constantCoeff p) := by
    apply MvPolynomial.ext
    intro d
    by_cases hzero : d = 0
    · subst d
      simp [constantCoeff]
    · have hnot : d ∉ p.support := fun hm => hzero (hsupport d hm)
      have hc : coeff d p = 0 := by
        by_contra hn
        exact hnot (mem_support_iff.mpr hn)
      have hzero' : (0 : Fin n →₀ ℕ) ≠ d := Ne.symm hzero
      simp [hc, hzero']
  refine ⟨constantCoeff p, ?_⟩
  intro a ha
  have he := mixY_eval (RingHom.id F) ρ t hρ a ha f
  have he' : eval (mixPoint a ρ t) f = eval₂Hom (RingHom.id F) (mixCoord a) p := by
    simpa [p, mixPoint] using he.symm
  rw [he', hp]
  simp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

theorem mixGood.const {ρ : Fin n → K} (hρ : ∀ i, ρ i ≠ 0)
    (hf : mixGood ρ t z f) {c : Frac K}
    (hc : ∀ a : Fin n × Bool → Frac K,
      (∀ i, liftK (ρ i) * (a (i,true)*a (i,false)) = liftK t) →
      eval (mixPoint a (liftK ∘ ρ) (liftK t)) f = c) : c ∈ mixRegSpace K z := by
  let a := fun j : Fin n × Bool => if j.2 then (1:K) else t/ρ j.1
  have hp (i) : ρ i * (a (i,true)*a (i,false)) = t := by
    simp only [a, if_true, Bool.false_eq_true, if_false, one_mul]
    field_simp [hρ i]
  have hg := hf a hp
  rw [map_mixPoint, hc] at hg
  · exact hg
  · intro i
    simpa only [Function.comp_apply, map_mul] using congrArg liftK (hp i)

theorem mixGood.base [CharZero K] (ha : AlgebraicIndependent ℚ ![q,t])
    (h : ℕ) (ho : tupleOmega (liftK t)
      (∏ i : Fin n, mixRho h (liftK q)⁻¹ (liftK t) i) b ∉ liftK.fieldRange)
    (hL : tupleSolution (liftK q) (liftK t)
      (∏ i : Fin n, mixRho h (liftK q)⁻¹ (liftK t) i) b L)
    (hf : mixGood (n := n) (mixRho h q⁻¹ t) t z f)
    (hd : ofLex (mixYLead (n := n) (mixRho h (liftK q)⁻¹ (liftK t)) (liftK t) f) = 0) :
    L f ∈ mixRegSpace K z := by
  have ha' := independent_field_map liftK ha
  have hq' : liftK q ≠ 0 := ha'.ne_zero 0
  have ht' : liftK t ≠ 0 := ha'.ne_zero 1
  obtain ⟨c,hc⟩ := mixY_const _ _ (mixRho_ne hq' ht' h) f hd
  have he := mix_descend_const ha' (liftK.mem_fieldRange_self q) (liftK.mem_fieldRange_self t)
    ho _ (mixRho_choices _ _ h) hL f c hc
  rw [he]
  refine mixGood.const (mixRho_ne (q := q) (t := t) (ha.ne_zero 0) (ha.ne_zero 1) h) hf ?_
  intro a hp
  change ∀ i, (liftK ∘ (mixRho h q⁻¹ t : Fin n → K)) i *
    (a (i,true)*a (i,false)) = liftK t at hp
  rw [mixRho_lift] at hp ⊢
  exact hc a hp

end
end BCMacdonald.Ward

/-! Regular descent at the mixed resonance. Induct on the generic image
before specialization, including when that image specializes to zero. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {h m I J : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

theorem mix_resonant (ha : AlgebraicIndependent ℚ ![q,t]) (hI : h ≤ I) (hJ : m ≤ J)
    (hb : ∀ i, Regular (b i) (b₀ i))
    (ho : tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b ∉ liftK.fieldRange)
    (hΩ : Regular (tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b) ((q^J)⁻¹*t^I))
    (hL : tupleSolution (liftK q) (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b L)
    (hf : mixGood (n := h+m) (mixRho h q⁻¹ t) t z f) : L f ∈ mixRegSpace K z := by
  rw [← mixRank_prod h m] at ho hΩ hL
  let ρ := (mixRho h (liftK q)⁻¹ (liftK t) : Fin (h+m) → Frac K)
  have ha' := independent_field_map liftK ha
  have hq' : liftK q ≠ 0 := ha'.ne_zero 0
  have ht' : liftK t ≠ 0 := ha'.ne_zero 1
  have hu' : ∀ r : ℕ, 0 < r → (liftK t)^r ≠ 1 :=
    fun r hr => (sub_ne_zero.mp (trans_units (ha'.transcendental 1) r hr)).symm
  have hD : ∀ g, L (mixOp hq' (liftK t) ρ b g) = 0 :=
    annihilates_operator hq' _ _ _ L hL.2
  refine mix_regular_induction ha (trans_ne_one (ha.transcendental 0))
    (trans_ne_one (ha.transcendental 1)) hI hJ hΩ L (mixOp hq' (liftK t) ρ b) hD
    (mixGood (n := h+m) (mixRho h q⁻¹ t) t z) (fun _ => z = true) (mixYLead ρ (liftK t))
    (fun _ hg hd => mixGood.base ha h ho hL hg hd) ?_ f hf
  intro g hg hd
  refine ⟨mixY_ordered h _ _ _ g, ?_, mixOp_drop hq' ht' hu' h b g hd, id⟩
  exact (hg.op ha hq' h hb).sub_smul hg
    (mixTheta_regular (q := q) (t := t) (ha.ne_zero 0) (ha.ne_zero 1) hΩ h _)

end
end BCMacdonald.Ward

/-! Evaluate polynomials whose coefficients and inputs are regular.
The support can shrink at specialization. -/
namespace BCMacdonald.Pole
open Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {ι : Type*} {x : Frac K} {y : K}

theorem Regular.natPow (h : Regular x y) (n : ℕ) : Regular (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using Ward.mix_regular_base (1 : K)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem regular_product (s : Finset ι) (x : ι → Frac K) (y : ι → K)
    (h : ∀ i ∈ s, Regular (x i) (y i)) :
    Regular (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,map_one] using Ward.mix_regular_base (1 : K)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem eval_on_superset {F : Type*} [Field F] {f : MvPolynomial ι F}
    {s : Finset (ι →₀ ℕ)} (hs : f.support ⊆ s) (x : ι → F) :
    eval x f = ∑ d ∈ s, coeff d f * ∏ i ∈ d.support, x i ^ d i := by
  rw [eval_eq]
  apply sum_subset hs
  intro i _ hi
  rw [notMem_support_iff.mp hi,zero_mul]

theorem regular_mv_eval {f : MvPolynomial ι (Frac K)} {g : MvPolynomial ι K}
    (hf : ∀ d, Regular (coeff d f) (coeff d g))
    {a : ι → Frac K} {b : ι → K} (ha : ∀ i, Regular (a i) (b i)) :
    Regular (eval a f) (eval b g) := by
  classical
  rw [eval_on_superset (subset_union_left (s₂ := g.support)),
    eval_on_superset (subset_union_right (s₁ := f.support))]
  exact regular_sum _ _ _ fun d _ =>
    (hf d).mul (regular_product _ _ _ fun i _ => (ha i).natPow _)

theorem regular_mapped_eval (f : MvPolynomial ι K)
    {a : ι → Frac K} {b : ι → K} (ha : ∀ i, Regular (a i) (b i)) :
    Regular (eval a (MvPolynomial.map liftK f)) (eval b f) := by
  apply regular_mv_eval _ ha
  intro d
  rw [coeff_map]
  exact Ward.mix_regular_base _

end
end BCMacdonald.Pole

namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {h m I J : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

theorem mix_resonant_eval (ha : AlgebraicIndependent ℚ ![q,t]) (hI : h ≤ I) (hJ : m ≤ J)
    (hb : ∀ i, Regular (b i) (b₀ i))
    (ho : tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b ∉ liftK.fieldRange)
    (hΩ : Regular (tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b) ((q^J)⁻¹*t^I))
    (hL : tupleSolution (liftK q) (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b L)
    (hf : ∀ (x : Fin h → K) (y : Fin m → K), (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
      eval (liftK ∘ mixPaired q t x y) f ∈ mixRegSpace K z) : L f ∈ mixRegSpace K z := by
  apply mix_resonant ha hI hJ hb ho hΩ hL
  intro a hp
  obtain ⟨x,y,hx,hy,he⟩ := mix_reconstruct (q := q) (t := t) (ha.ne_zero 0) (ha.ne_zero 1)
    (trans_units (ha.transcendental 1)) h m a hp
  rw [he]
  exact hf x y hx hy

theorem lifted_rows {E : Type*} [Field E] [CharZero E] (φ : K →+* E) {s : K}
    (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t]) {T : E} {c : Fin 4 → E}
    (ho : tupleOmega (φ t) T c ∉ φ.fieldRange) : HasRows (φ q) (φ t) T c :=
  rows_exist (s := φ s) (by rw [← map_pow,hs]) (independent_field_map φ ha)
    (φ.mem_fieldRange_self q) (φ.mem_fieldRange_self t) ho

end
end BCMacdonald.Ward

/-! A moving translation at a mixed rank. Only the specialized shift
needs to be an alphabet of the indicated size. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {h m I J : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

variable {r l : ℕ}

omit [CharZero K] in
theorem mixAlphabet_append (q t : K) (x : Fin h → K) (y : Fin m → K)
    (u : Fin r → K) (v : Fin l → K) :
    mixAlphabet q t x y + mixAlphabet q t u v =
      mixAlphabet q t (Fin.append x u) (Fin.append y v) := by
  funext k
  simp only [Pi.add_apply, mixAlphabet, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem mixPaired_shift_zero (ha : AlgebraicIndependent ℚ ![q,t])
    (i : ColShape) (hout : m+m+l < i.row (h+h+r))
    (x : Fin h → K) (y : Fin m → K) (u : Fin r → K) (v : Fin l → K) :
    eval (mixPaired q t x y + mixAlphabet q t u v) (monicP ha i) = 0 := by
  rw [mixPaired,mixAlphabet_append]
  exact mixed_hook_vanishing ha i hout _ _

theorem mixed_rank_shift_zero (ha : AlgebraicIndependent ℚ ![q,t]) (hI : h ≤ I) (hJ : m ≤ J)
    (hb : ∀ i, Regular (b i) (b₀ i))
    (ho : tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b ∉ liftK.fieldRange)
    (hΩ : Regular (tupleOmega (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b) ((q^J)⁻¹*t^I))
    (hL : tupleSolution (liftK q) (liftK t) ((liftK t)^h*((liftK q)⁻¹)^m) b L)
    {a : ℕ → Frac K} {u : Fin r → K} {v : Fin l → K}
    (huv : ∀ k, Regular (a k) (mixAlphabet q t u v k))
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    Regular (L (translateP a (monicP (independent_field_map liftK ha) i))) 0 := by
  have he : L (translateP a (monicP (independent_field_map liftK ha) i)) ∈
      mixRegSpace K true := by
    refine mix_resonant_eval ha hI hJ hb ho hΩ hL ?_
    intro x y _ _
    rw [eval_translateP, ← map_monicP liftK ha]
    exact ⟨_, regular_mapped_eval (monicP ha i) (a := (liftK ∘ mixPaired q t x y) + a)
      (b := mixPaired q t x y + mixAlphabet q t u v)
      (fun k => (mix_regular_base _).add (huv k)),
      fun _ => mixPaired_shift_zero ha i hout x y u v⟩
  obtain ⟨c,hc,hz⟩ := he
  exact hz rfl ▸ hc

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {h m I J : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

theorem flipLetters_regular (t : K) (hb : ∀ i, Regular (b i) (b₀ i)) (hn : ∀ i, b₀ i ≠ 0)
    (S : Finset (Fin 4)) (i : Fin 4) :
    Regular (flipLetters (liftK t) b S i) (flipLetters t b₀ S i) := by
  by_cases hi : i ∈ S
  · rw [flipLetters,flipLetters,if_pos hi,if_pos hi]
    exact (mix_regular_base t).div (hb i) (hn i)
  · simpa only [flipLetters, if_neg hi] using hb i

theorem flipShift_regular (hu : Kernel.UnitsAt t) (hb : ∀ i, Regular (b i) (b₀ i))
    (hn : ∀ i, b₀ i ≠ 0) (S : Finset (Fin 4)) (k : ℕ) :
    Regular (flipShift (liftK t) b S k) (flipShift t b₀ S k) := by
  apply regular_sum
  intro i _
  have h1 : Regular (1 : Frac K) 1 := by simpa only [map_one] using mix_regular_base (1 : K)
  exact (((hb i).natPow _).sub (((mix_regular_base t).div (hb i) (hn i)).natPow _)).div
    (h1.sub ((mix_regular_base t).natPow _)) (hu _ (Nat.succ_pos k))

theorem tupleOmega_regular (ht : t ≠ 0) {T : Frac K} {U : K} (hT : Regular T U)
    (hb : ∀ i, Regular (b i) (b₀ i)) :
    Regular (tupleOmega (liftK t) T b) (tupleOmega t U b₀) := by
  rw [tupleOmega_prod,tupleOmega_prod]
  exact ((hT.natPow 2).mul (regular_product _ _ _ (fun i _ => hb i))).div
    ((mix_regular_base t).natPow 2) (pow_ne_zero _ ht)

theorem mixOmega_outside {Ω : Frac K} {ω : K} (hv : Regular Ω ω) (hn : Ω ≠ liftK ω) :
    Ω ∉ liftK.fieldRange := by
  intro h
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp h
  subst Ω
  exact hn (congrArg liftK ((mix_regular_base x).unique hv))

end
end BCMacdonald.Ward

/-! A single restriction in the two-line argument. The moving parameters
may vary freely subject to fixed flipped rank, transversality, and the
specialized boundary and letter conditions. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {h m I J : ℕ} {q t : K} {z : Bool}
    {f : MvPolynomial ℕ (Frac K)} {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    {L : MvPolynomial ℕ (Frac K) →ₗ[Frac K] Frac K}

variable {r l : ℕ} {S : Finset (Fin 4)} {s U : K} {T : Frac K}

set_option maxHeartbeats 950000 in
theorem mixed_flip_zero (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hI : h ≤ I) (hJ : m ≤ J) (hb : ∀ i, Regular (b i) (b₀ i)) (hn : ∀ i, b₀ i ≠ 0)
    (hT : Regular T U) (he : Even S.card)
    (hr : flipRank (liftK t) T b S = (liftK t)^h*((liftK q)⁻¹)^m)
    (hΩ : tupleOmega t U b₀ = (q^J)⁻¹*t^I)
    (hm : tupleOmega (liftK t) T b ≠ liftK (tupleOmega t U b₀))
    (H : HasRows (liftK q) (liftK t) T b)
    {u : Fin r → K} {v : Fin l → K} (x : ℕ → K)
    (hx : flipShift t b₀ S + x = mixAlphabet q t u v)
    (i : ColShape) (hout : m+m+l < i.row (h+h+r)) :
    Regular (rowsAt H (translateP (liftK ∘ x) (monicP (independent_field_map liftK ha) i))) 0 := by
  have ha' := independent_field_map liftK ha
  have ht : t ≠ 0 := ha.ne_zero 1
  have ht' : liftK t ≠ 0 := ha'.ne_zero 1
  have hn' : ∀ j, b j ≠ 0 := fun j => (hb j).ne_zero (hn j)
  have hv := tupleOmega_regular ht hT hb
  have ho := mixOmega_outside hv hm
  rw [← flipOmega ht' hn' T he] at ho hv
  have H' := lifted_rows liftK hs ha ho
  have hf := even_flip ht' (trans_units (ha'.transcendental 1)) hn' he
    (rowsAt_unique H) (rowsAt_spec H')
  rw [hf,translateP_add]
  have hL := rowsAt_spec H'
  generalize rowsAt H' = M at hL ⊢
  rw [hr] at ho hv hL
  rw [hΩ] at hv
  refine mixed_rank_shift_zero ha hI hJ (flipLetters_regular t hb hn S) ho hv hL
    (u := u) (v := v) ?_ i hout
  intro k
  rw [← hx]
  exact (flipShift_regular (trans_units (ha.transcendental 1)) hb hn S k).add
    (mix_regular_base (x k))

end
end BCMacdonald.Ward

/-! Individual letter identities in the two columns of the shift table.
The relations also cover the negative square roots. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {q t b u : F}

def mixLetter (t b : F) (k : ℕ) := (b^(k+1) - (t/b)^(k+1))/(1-t^(k+1))

theorem mixLetter_def (t b : F) (k : ℕ) :
    mixLetter t b k = (b^(k+1) - (t/b)^(k+1))/(1-t^(k+1)) := rfl

theorem mixLetter_fixed (hb : b ≠ 0) (he : b^2 = t) (k : ℕ) : mixLetter t b k = 0 := by
  have hh : t/b = b := by rw [div_eq_iff hb, ← sq, he]
  rw [mixLetter,hh,sub_self,zero_div]

theorem mixLetter_C (hb : b ≠ 0) (ht : u*b = t) (hq : q*u = b) (k : ℕ) :
    mixLetter t b k = -((1-q^(k+1))/(1-t^(k+1))) * u^(k+1) := by
  have h : t/b = u := (eq_div_iff hb).mpr ht |>.symm
  rw [mixLetter,h,← hq,mul_pow,← neg_div,div_mul_eq_mul_div]
  ring

theorem mixLetter_B (hb : b ≠ 0) (hu : Kernel.UnitsAt t) (hi : u*b = 1) (hq : q*u = b)
    (k : ℕ) : mixLetter t b k = u^(k+1) - ((1-q^(k+1))/(1-t^(k+1))) * u^(k+1) := by
  have h : t/b = t*u := by rw [div_eq_iff hb, mul_assoc,hi,mul_one]
  rw [mixLetter,h,← hq,mul_pow,mul_pow]
  field_simp [hu (k+1) (Nat.succ_pos k)]
  ring

theorem mixLetter_t (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (k : ℕ) :
    mixLetter t t k = -1 := by
  rw [mixLetter,div_self ht,one_pow,div_eq_iff (hu (k+1) (Nat.succ_pos k))]
  ring

theorem mixLetter_neg_one (hu : Kernel.UnitsAt t) (k : ℕ) :
    mixLetter t (-1) k = (-1)^(k+1) := by
  rw [mixLetter,div_neg,div_one,← neg_one_mul t,mul_pow,div_eq_iff (hu (k+1) (Nat.succ_pos k))]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {s d q t : F}

theorem mix_table_C (hs : s ≠ 0) (hs2 : s^2 = q) (hd : d ≠ 0) (hd2 : d^2 = t) :
    let b : Fin 4 → F := ![d,-d,s*d,-(s*d)]
    let u := d/s
    flipShift t b ∅ + 0 = mixAlphabet q t ![] ![] ∧
    flipShift t b univ + 0 = mixAlphabet q t ![] ![u,-u] ∧
    flipShift t b {0,2} + 0 = mixAlphabet q t ![] ![u] ∧
    flipShift t b {1,3} + 0 = mixAlphabet q t ![] ![-u] := by
  intro b u
  have hp : s*d ≠ 0 := mul_ne_zero hs hd
  have hv : u * (s*d) = t := by
    unfold u; rw [← hd2]; field_simp
  have hq : q*u = s*d := by
    unfold u
    rw [← hs2]
    field_simp
  have hv' : (-u) * (-(s*d)) = t := by rw [neg_mul_neg,hv]
  have hq' : q*(-u) = -(s*d) := by rw [mul_neg,hq]
  refine ⟨?_,?_,?_,?_⟩ <;> funext k
  all_goals
    have e₀ := mixLetter_fixed hd hd2 k
    have e₁ := mixLetter_fixed (neg_ne_zero.mpr hd) (by rw [neg_sq,hd2] : (-d)^2 = t) k
    have e₂ := mixLetter_C hp hv hq k
    have e₃ := mixLetter_C (neg_ne_zero.mpr hp) hv' hq' k
    have t₂ := e₂
    have t₃ := e₃
    change mixLetter t (b 2) k = _ at t₂
    change mixLetter t (b 3) k = _ at t₃
    rw [Pi.add_apply,flipShift,mixAlphabet]
    simp only [← mixLetter_def, sum_pair (by decide : (0 : Fin 4) ≠ 2),
      sum_pair (by decide : (1 : Fin 4) ≠ 3), sum_empty, t₂, t₃]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
      Pi.zero_apply, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, e₀, e₁, e₂, e₃]
    ring

theorem mix_table_B (hs : s ≠ 0) (hs2 : s^2 = q) (ht : t ≠ 0) (hu : Kernel.UnitsAt t) :
    let b : Fin 4 → F := ![t,-1,s,-s]
    let u := s⁻¹
    flipShift t b ∅ + 1 = mixAlphabet q t ![1] ![] ∧
    flipShift t b univ + 1 = mixAlphabet q t ![-1,u,-u] ![u,-u] ∧
    flipShift t b {0,2} + 1 = mixAlphabet q t ![u] ![u] ∧
    flipShift t b {1,3} + 1 = mixAlphabet q t ![1,-1,-u] ![-u] := by
  intro b u
  have hp : s ≠ 0 := hs
  have hv : u * (s) = 1 := by
    exact inv_mul_cancel₀ hs
  have hq : q*u = s := by
    unfold u
    rw [← hs2]
    field_simp
  have hv' : (-u) * (-(s)) = 1 := by rw [neg_mul_neg,hv]
  have hq' : q*(-u) = -(s) := by rw [mul_neg,hq]
  refine ⟨?_,?_,?_,?_⟩ <;> funext k
  all_goals
    have e₀ := mixLetter_t ht hu k
    have e₁ := mixLetter_neg_one hu k
    have e₂ := mixLetter_B hp hu hv hq k
    have e₃ := mixLetter_B (neg_ne_zero.mpr hp) hu hv' hq' k
    have t₂ := e₂
    have t₃ := e₃
    change mixLetter t (b 2) k = _ at t₂
    change mixLetter t (b 3) k = _ at t₃
    rw [Pi.add_apply,flipShift,mixAlphabet]
    simp only [← mixLetter_def, sum_pair (by decide : (0 : Fin 4) ≠ 2),
      sum_pair (by decide : (1 : Fin 4) ≠ 3), sum_empty, t₂, t₃]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
      Pi.one_apply, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, one_pow, e₀, e₁, e₂, e₃]
    ring

end
end BCMacdonald.Ward

/-! Box and alphabet counts for the two restrictions when a pole is possible. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {s q t : F} {k δ m e : ℕ}

theorem mix_restriction_indices (hk : δ ≤ k) (he : e ≤ 1) (hl : 0 < m+m+e) :
    k ≤ k+k-δ ∧ m ≤ m+m+e-1 ∧ k-δ ≤ k+k-δ ∧ m+e-1 ≤ m+m+e-1 ∧
    (k-δ)+(k-δ)+3*δ = k+k+δ ∧ (m+e-1)+(m+e-1)+(2-e) = m+m+e := by omega

def mixedTarget (t s : F) (k m e : ℕ) := t^k * ((s^2)⁻¹)^m * (s⁻¹)^e

theorem mix_first_rank (ht : t ≠ 0) (hs : s ≠ 0) (hsq : s^2 = q)
    (b : Fin 4 → F) (hb : b 0*b 2 = t*s) (k m : ℕ) (he : e ≤ 1) :
    flipRank t (mixedTarget t s k m e) b (if e = 0 then ∅ else {0,2}) =
      t^k*(q⁻¹)^m := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simp [mixedTarget,flipRank,hsq]
  · rw [if_neg (by decide),flipRank_pair _ _ _ (by decide : (0 : Fin 4) ≠ 2),
      mul_assoc,hb,mixedTarget,hsq,pow_one]
    field_simp

theorem mix_second_rank (ht : t ≠ 0) (hs : s ≠ 0) (hsq : s^2 = q)
    (b : Fin 4 → F) (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s)
    (hk : δ ≤ k) (he : e ≤ 1) (hl : 0 < m+m+e) :
    flipRank t (mixedTarget t s k m e) b (if e = 0 then ∅ else {0,2})ᶜ =
      t^(k-δ)*(q⁻¹)^(m+e-1) := by
  have hc' : b 1*b 3 = t*s/t^δ := (eq_div_iff (pow_ne_zero _ ht)).mpr hc
  rw [pow_sub₀ _ ht hk, ← hsq]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [if_pos rfl, compl_empty,flipRank_full, Nat.add_zero, pow_sub₀ _ (inv_ne_zero (pow_ne_zero 2 hs)) (by omega : 1 ≤ m)]
    rw [show ∀ T, T*b 0*b 1/t*b 2*b 3/t = T*(b 0*b 2)*(b 1*b 3)/t^2 by
      intro T; ring, hb,hc',mixedTarget,pow_zero,pow_one]
    field_simp
  · rw [if_neg (by decide), show ({0,2} : Finset (Fin 4))ᶜ = {1,3} by decide,
      flipRank_pair _ _ _ (by decide : (1 : Fin 4) ≠ 3),mul_assoc,hc',mixedTarget,
      pow_one,Nat.add_sub_cancel]
    field_simp

theorem mix_target_omega (ht : t ≠ 0) (hs : s ≠ 0) (hsq : s^2 = q)
    (b : Fin 4 → F) (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s)
    (hk : δ ≤ k) (he : e ≤ 1) (hl : 0 < m+m+e) :
    tupleOmega t (mixedTarget t s k m e) b = (q^(m+m+e-1))⁻¹*t^(k+k-δ) := by
  have hev : Even (if e = 0 then (∅ : Finset (Fin 4)) else {0,2}).card := by
    split <;> decide
  rw [← flipRank_compl _ _ _ hev,mix_first_rank ht hs hsq b hb k m he,
    mix_second_rank ht hs hsq b hb hc hk he hl, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show k+(k-δ) = k+k-δ by omega, show m+(m+e-1) = m+m+e-1 by omega, inv_pow, mul_comm]

end
end BCMacdonald.Ward
