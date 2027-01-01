import Mathlib.Algebra.Polynomial.RingDivision
import Proof.Descent

namespace BCMacdonald.Ward
open Pole Grid
noncomputable section

variable {K : Type*} [Field K]

def mixRegSpace (K : Type*) [Field K] (zero : Bool) : Submodule K (Frac K) where
  carrier := {x | ∃ a : K, Regular x a ∧ (zero = true → a = 0)}
  zero_mem' := ⟨0, regular_zero, fun _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,ha,haz⟩ := hx
    obtain ⟨b,hb,hbz⟩ := hy
    exact ⟨a+b,ha.add hb,fun hz => by rw [haz hz,hbz hz,add_zero]⟩
  smul_mem' := by
    intro c x hx
    obtain ⟨a,ha,haz⟩ := hx
    have hmap : (algebraMap K (Frac K)) c = liftK c := by
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Frac K)]
      rfl
    change ∃ b : K, Regular (c • x) b ∧ (zero = true → b = 0)
    rw [Algebra.smul_def]
    have hc : Regular (liftK c) c := by
      simpa only [Grid.liftK, RingHom.comp_apply, Polynomial.eval_C] using
        regular_incl (Polynomial.C c)
    refine ⟨c*a,hc.mul ha,fun hz => ?_⟩
    rw [haz hz, mul_zero]

theorem mixReg_iff (z : Bool) (x : Frac K) :
    x ∈ mixRegSpace K z ↔ ∃ a : K, Regular x a ∧ (z = true → a = 0) := Iff.rfl

theorem mixReg_mul {x y : Frac K} {z : Bool}
    (hx : x ∈ mixRegSpace K false) (hy : y ∈ mixRegSpace K z) :
    x * y ∈ mixRegSpace K z := by
  obtain ⟨a,ha,_⟩ := (mixReg_iff (K := K) false x).mp hx
  obtain ⟨b,hb,hbz⟩ := (mixReg_iff (K := K) z y).mp hy
  exact (mixReg_iff (K := K) z (x*y)).mpr
    ⟨a*b,ha.mul hb,fun hz => by rw [hbz hz, mul_zero]⟩

end
end BCMacdonald.Ward

/-! Regularity is tested only on paired points over the ground field.
Extension from separated points uses linear projections of the value field. -/
namespace BCMacdonald.Ward
open Pole Grid MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {ρ : Fin n → K}
  {q t : K} {z : Bool} {f g : MvPolynomial ℕ (Frac K)}

theorem mix_lift_eq : algebraMap K (Frac K) = liftK := by
  ext x
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Frac K)]
  rfl

def mixGood (ρ : Fin n → K) (t : K) (z : Bool) (f : MvPolynomial ℕ (Frac K)) : Prop :=
  ∀ a : Fin n × Bool → K, (∀ i, ρ i * (a (i,true) * a (i,false)) = t) →
    eval (liftK ∘ mixPoint a ρ t) f ∈ mixRegSpace K z

theorem mixGood_extend [Infinite K] (ht : t ≠ 0) (h1 : t ≠ 1) (q : K)
    (hf : ∀ a, MixPairs a ρ t → (∀ j, a j^2 ≠ q) →
      eval (liftK ∘ mixPoint a ρ t) f ∈ mixRegSpace K z) : mixGood ρ t z f := by
  intro a hp
  rw [← mix_lift_eq] at hf ⊢
  exact mix_extend_space ht h1 q _ f hf hp

theorem mixGood.sub_smul (hg : mixGood ρ t z g) (hf : mixGood ρ t z f)
    {θ : Frac K} {v : K} (hθ : Regular θ v) : mixGood ρ t z (g - θ • f) := by
  intro a ha
  rw [map_sub, smul_eq_C_mul, map_mul, eval_C]
  exact (mixRegSpace K z).sub_mem (hg a ha)
    (mixReg_mul ⟨v,hθ,by simp⟩ (hf a ha))

theorem mixBoundary_regular {b : Fin 4 → Frac K} {b₀ : Fin 4 → K}
    (hb : ∀ i, Regular (b i) (b₀ i)) {a : K} (ht : a^2 ≠ t) (hq : a^2 ≠ q) :
    mixBoundary (liftK q) (liftK t) (b 0) (b 1) (b 2) (b 3) (liftK a) ∈
      mixRegSpace K false := by
  have ha := mix_regular_base a
  have hs : Regular ((liftK a)^2) (a^2) := by rw [← map_pow]; exact mix_regular_base _
  refine ⟨mixBoundary q t (b₀ 0) (b₀ 1) (b₀ 2) (b₀ 3) a, ?_, by simp⟩
  exact ((((ha.sub (hb 0)).mul (ha.sub (hb 1))).mul (ha.sub (hb 2))).mul
    (ha.sub (hb 3))).div ((hs.sub (mix_regular_base t)).mul (hs.sub (mix_regular_base q)))
      (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hq))

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {K E κ : Type*} [Field K] [Field E] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem MixPairs.map {a : κ × Bool → K} {ρ : κ → K} {t : K}
    (L : MixPairs a ρ t) (ψ : K →+* E) :
    MixPairs (ψ ∘ a) (ψ ∘ ρ) (ψ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    apply L.inj
    exact ψ.injective h
  · intro i
    simpa only [Function.comp_apply, map_mul] using congrArg ψ (L.pair i)
  · exact (map_ne_zero_iff ψ ψ.injective).mpr L.t0
  · intro ht
    apply L.t1
    exact ψ.injective (by simpa using ht)
  · intro i he
    apply L.edge i
    exact ψ.injective (by simpa using he)

omit [DecidableEq κ] in
theorem map_mixPoint (ψ : K →+* E) (a : κ × Bool → K) (ρ : κ → K)
    (t : K) :
    ψ ∘ mixPoint a ρ t = mixPoint (ψ ∘ a) (ψ ∘ ρ) (ψ t) := by
  funext r
  simp [mixPoint, mixPowers, pairRho, Function.comp_apply, map_sum, map_pow]

omit [Fintype κ] in
theorem map_mixChange (ψ : K →+* E) (a : κ × Bool → K) (q : K)
    (j : κ × Bool) (w : K) :
    ψ ∘ mixChange a q j w = mixChange (ψ ∘ a) (ψ q) j (ψ w) := by
  funext i
  by_cases hi : i = mixOther j
  · subst i
    have hne := mixOther_ne j
    simp [mixChange, Function.comp_apply, map_mul, map_inv₀]
  · by_cases hj : i = j
    · subst i
      simp [mixChange, Function.comp_apply, hi, map_mul]
    · simp [mixChange, Function.comp_apply, hi, hj]

theorem map_mixWeight (ψ : K →+* E) (a : κ × Bool → K) (ρ : κ → K)
    (j : κ × Bool) :
    ψ (mixWeight univ a (pairRho ρ) j) =
      mixWeight univ (ψ ∘ a) (pairRho (ψ ∘ ρ)) j := by
  simp [mixWeight, pairRho, Function.comp_apply, map_mul, map_sub, map_div₀]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial

variable {F E : Type*} [Field F] [Field E]

noncomputable def mixCheb (c : F) : ℕ → Polynomial F
  | 0 => 2
  | 1 => X
  | k+2 => X * mixCheb c (k+1) - C c * mixCheb c k

theorem mixCheb_eval (ψ : F →+* E) (c : F) (x y : E) (h : x*y = ψ c) (k : ℕ) :
    Polynomial.eval₂ ψ (x+y) (mixCheb c k) = x^k + y^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [mixCheb]
  | one => simp [mixCheb]
  | more k hk hk1 =>
      simp only [mixCheb, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hk, hk1]
      rw [← h]
      ring

end BCMacdonald.Ward

/-! Pair-sum coordinates for the mixed image. The recurrence for a
pair of product c is Hₖ₊₂ = Y Hₖ₊₁ − c Hₖ. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F E A : Type*} [Field F] [Field E] [CommRing A] {n : ℕ}

def mixY (ρ : Fin n → F) (t : F) : MvPolynomial ℕ F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun k => ∑ i, C ((1-(ρ i)^(k+1))/(1-t^(k+1))) *
    Polynomial.eval₂ C (X i) (mixCheb (t/ρ i) (k+1))

theorem mixCheb_hom (g : MvPolynomial (Fin n) F →+* A) (ψ : F →+* A)
    (hc : ∀ a, g (C a) = ψ a) (i : Fin n) (c : F) (j : ℕ) :
    g (Polynomial.eval₂ C (X i) (mixCheb c j)) =
      Polynomial.eval₂ ψ (g (X i)) (mixCheb c j) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [mixCheb]; rw [one_add_one_eq_two.symm,map_add,map_one,one_add_one_eq_two]
  | one => simp [mixCheb]
  | more k hk hk1 =>
    simp only [mixCheb,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_X,
      Polynomial.eval₂_C,map_sub,map_mul,hc,hk,hk1]

def mixCoord (a : Fin n × Bool → E) (i : Fin n) := a (i,true) + a (i,false)

theorem mixY_eval (ψ : F →+* E) (ρ : Fin n → F) (t : F) (hρ : ∀ i, ρ i ≠ 0)
    (a : Fin n × Bool → E) (ha : ∀ i, ψ (ρ i) * (a (i,true)*a (i,false)) = ψ t)
    (f : MvPolynomial ℕ F) :
    eval₂Hom ψ (mixCoord a) (mixY ρ t f) =
      eval (mixPoint a (ψ ∘ ρ) (ψ t)) (MvPolynomial.map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [mixY,eval₂Hom_C]
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p k hp =>
    rw [map_mul,map_mul,hp,map_mul,map_mul,map_X,eval_X]
    congr 1
    rw [mixY, aeval_X, map_sum, mixPoint, mixPowers, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have he : a (i,true) * a (i,false) = ψ (t/ρ i) := by
      rw [map_div₀, eq_div_iff (by rw [← map_zero ψ]; exact ψ.injective.ne (hρ i)), mul_comm]
      exact ha i
    rw [map_mul, eval₂Hom_C, mixCheb_hom _ ψ (fun c => eval₂Hom_C _ _ _),
      eval₂Hom_X', mixCoord, mixCheb_eval ψ _ _ _ he, Fintype.sum_bool]
    simp only [map_div₀,map_sub,map_one,map_pow,pairRho,Function.comp_apply,mul_add]

theorem mixY_perm (ρ : Fin n → F) (t : F) (e : Equiv.Perm (Fin n))
    (he : ∀ i, ρ (e i) = ρ i) (f : MvPolynomial ℕ F) :
    rename e (mixY ρ t f) = mixY ρ t f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [mixY]
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p k hp =>
    rw [map_mul,map_mul,hp]
    congr 1
    rw [mixY, aeval_X, map_sum]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [map_mul,rename_C,he]
    congr 1
    exact (mixCheb_hom (rename e).toRingHom C (fun c => rename_C _ _) i _ _).trans
      (by rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X])

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x y : E}
    {d d' : Lex (Fin n →₀ ℕ)} {c c' : F}

abbrev mixBase (φ : MvPolynomial (Fin n) F →+* E) := φ.comp (C : F →+* MvPolynomial (Fin n) F)

theorem MixLead.one : MixLead φ 1 0 1 := by simpa using MixLead.const φ 1

theorem MixLead.neg (hx : MixLead φ x d c) : MixLead φ (-x) d (-c) := by
  simpa using (MixLead.const φ (-1)).mul hx

theorem MixLead.sub (hx : MixLead φ x d c) (hy : MixLead φ y d c') :
    MixLead φ (x-y) d (c-c') := by simpa [sub_eq_add_neg] using hx.plus hy.neg

theorem MixLead.times (hx : MixLead φ x 0 c) (hy : MixLead φ y d c') :
    MixLead φ (x*y) d (c*c') := by simpa only [zero_add] using hx.mul hy

theorem MixLead.left (a : F) (hy : MixLead φ y d c') :
    MixLead φ (mixBase φ a * y) d (a*c') := (MixLead.const φ a).times hy

theorem MixLead.ne_zero (hx : MixLead φ x d c) (hφ : Function.Injective φ) (hc : c ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  exact hc (hx.unique hφ MixLead.of_zero)

theorem MixLead.above (hx : MixLead φ x d c) (hd : d < d') : MixLead φ x d' 0 := by
  obtain ⟨u,p,b,hu,hp,h⟩ := hx
  have he := add_lt_add_left hd b
  have ha := hp.raise (show d+b < d'+b from add_lt_add_left hd _).le
  rw [if_neg (ne_of_lt he)] at ha
  exact ⟨u,p,b,hu,ha,h⟩

theorem MixLead.power (hx : MixLead φ x d c) (k : ℕ) :
    MixLead φ (x^k) (k • d) (c^k) := by
  induction k with
  | zero => simp only [pow_zero, zero_smul]; exact MixLead.one
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul hx

theorem MixLead.product {ι : Type*} {s : Finset ι} {f : ι → E} {g : ι → F}
    {b : ι → Lex (Fin n →₀ ℕ)} (h : ∀ i ∈ s, MixLead φ (f i) (b i) (g i)) :
    MixLead φ (∏ i ∈ s, f i) (∑ i ∈ s, b i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using (MixLead.one (φ := φ))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem mix_X_pos (i : Fin n) : (0 : Lex (Fin n →₀ ℕ)) < toLex (Finsupp.single i 1) := by
  apply lt_of_le_of_ne (bot_le)
  intro h
  have he := DFunLike.congr_fun (congrArg ofLex h) i
  change (0 : Fin n →₀ ℕ) i = Finsupp.single i 1 i at he
  simp at he

theorem mix_X_ne (hφ : Function.Injective φ) (i : Fin n) : φ (X i) ≠ 0 :=
  ((mix_X_bound i).intoMix φ).ne_zero hφ one_ne_zero

end
end BCMacdonald.Ward

/-! The leading term of a polynomial after substituting rational
expressions with distinct coordinate leaders. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x : Fin n → E} {w : Fin n → F}

def mixW (w : Fin n → F) (d : Fin n →₀ ℕ) := d.prod fun i k => w i^k

theorem mixW_one (d : Fin n →₀ ℕ) : mixW (1 : Fin n → F) d = 1 := by
  simp [mixW,Finsupp.prod]

theorem mixW_update (i : Fin n) (r : F) (d : Fin n →₀ ℕ) :
    mixW (Function.update 1 i r) d = r^(d i) := by
  unfold mixW Finsupp.prod
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem mix_expansion (d : Fin n →₀ ℕ) :
    (∑ i ∈ d.support, d i • toLex (Finsupp.single i (1:ℕ))) = toLex d := by
  change (∑ i ∈ d.support, d i • Finsupp.single i (1:ℕ)) = d
  refine Eq.trans ?_ (Finsupp.sum_single d)
  refine sum_congr rfl fun i _ => ?_
  ext j
  by_cases hij : i = j <;> simp [hij]

theorem mix_eval_monomial
    (hx : ∀ i, MixLead φ (x i) (toLex (Finsupp.single i 1)) (w i))
    (d : Fin n →₀ ℕ) (c : F) :
    MixLead φ (eval₂Hom (mixBase φ) x (monomial d c)) (toLex d) (c * mixW w d) := by
  rw [eval₂Hom_monomial]
  apply MixLead.left
  rw [← mix_expansion d]
  exact MixLead.product fun i _ => (hx i).power (d i)

theorem mix_eval_bound (hx : ∀ i, MixLead φ (x i) (toLex (Finsupp.single i 1)) (w i))
    {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)} {c : F} (hp : LexBound p d c) :
    MixLead φ (eval₂Hom (mixBase φ) x p) d (c * mixW w (ofLex d)) := by
  let g := fun j => if toLex j = d then coeff j p * mixW w j else 0
  have he : ∑ j ∈ p.support, g j = c * mixW w (ofLex d) := by
    rw [sum_eq_single (ofLex d)]
    · simp [g,hp.2]
    · intro j _ hj
      simp only [g,if_neg (show toLex j ≠ d from fun h => hj (congrArg ofLex h))]
    · intro hj
      simp [g,notMem_support_iff.mp hj]
  rw [← he]
  conv => arg 2; rw [p.as_sum, map_sum]
  refine MixLead.sum fun j hj => ?_
  have hle : toLex j ≤ d := (le_sup (f := toLex) hj).trans hp.1
  unfold g
  rcases hle.eq_or_lt with h|h
  · rw [if_pos h, ← h]
    exact mix_eval_monomial hx _ _
  · rw [if_neg h.ne]
    exact (mix_eval_monomial hx j _).above h

theorem mix_eval_reflect (hφ : Function.Injective φ)
    (hx : ∀ i, MixLead φ (x i) (toLex (Finsupp.single i 1)) 1)
    {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)} {c : F}
    (hp : MixLead φ (eval₂Hom (mixBase φ) x p) d c) : LexBound p d c := by
  have he {b : Lex (Fin n →₀ ℕ)} {a : F} (h : LexBound p b a) :
      MixLead φ (eval₂Hom (mixBase φ) x p) b a := by
    simpa only [mixW_one, mul_one] using mix_eval_bound (w := 1) hx h
  have hb : p.supDegree toLex ≤ d := by
    by_contra! h
    have hz := MixLead.unique hφ (he (LexBound.of_leader rfl rfl)) (hp.above h)
    rw [leadingCoeff_eq_zero toLex.injective] at hz
    subst p
    have h0 : (0 : MvPolynomial (Fin n) F).supDegree toLex ≤ d := bot_le
    exact h.not_ge h0
  exact ⟨hb, MixLead.unique hφ (he ⟨hb,rfl⟩) hp⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E}

theorem mix_inv_small (hφ : Function.Injective φ) (i : Fin n) :
    MixLead φ ((φ (X i))⁻¹) 0 0 := by
  let b : Lex (Fin n →₀ ℕ) := toLex (Finsupp.single i 1)
  have hu : LexBound (X i : MvPolynomial (Fin n) F) b 1 := by
    simpa [b] using mix_X_bound i
  have hp : LexBound (1 : MvPolynomial (Fin n) F) b 0 := by
    have h0 : LexBound (1 : MvPolynomial (Fin n) F) 0 1 := by
      simpa using (LexBound.of_leader (supDegree_toLex_C (σ := Fin n) (1:F))
        (leadingCoeff_toLex_C (1:F)))
    have hp := h0.raise (mix_X_pos i).le
    rw [if_neg (mix_X_pos i).ne] at hp
    simpa [b] using hp
  have hXi : φ (X i) ≠ 0 := mix_X_ne hφ i
  refine ⟨X i, 1, b, hu, by simpa [b] using hp, ?_⟩
  rw [map_one]
  exact inv_mul_cancel₀ hXi

theorem mix_ratio_small (hφ : Function.Injective φ) {i j : Fin n} (h : i < j) :
    MixLead φ (φ (X j) / φ (X i)) 0 0 := by
  let b : Lex (Fin n →₀ ℕ) := toLex (Finsupp.single i 1)
  have hu : LexBound (X i : MvPolynomial (Fin n) F) b 1 := by
    simpa [b] using mix_X_bound i
  have hj : toLex (Finsupp.single j (1:ℕ)) < b := by
    dsimp [b]
    exact Finsupp.Lex.single_lt_iff.mpr h
  have hp : LexBound (X j : MvPolynomial (Fin n) F) b 0 := by
    have hX : LexBound (X j : MvPolynomial (Fin n) F)
        (toLex (Finsupp.single j 1)) 1 := mix_X_bound j
    have hraise := hX.raise hj.le
    rw [if_neg hj.ne] at hraise
    simpa [b] using hraise
  have hXi : φ (X i) ≠ 0 := mix_X_ne hφ i
  refine ⟨X i, X j, b, hu, by simpa [b] using hp, ?_⟩
  exact div_mul_cancel₀ (φ (X j)) hXi

theorem mix_lead_inv_one (hφ : Function.Injective φ) {x : E}
    (hx : MixLead φ x 0 1) : MixLead φ x⁻¹ 0 1 := by
  obtain ⟨u,p,b,hu,hp,h⟩ := hx
  have hp' : LexBound p b 1 := by simpa using hp
  have hpcoeff : coeff (ofLex b) p ≠ 0 := by
    rw [hp'.2]
    exact one_ne_zero
  have hp0 : p ≠ 0 := by
    intro hpz
    subst p
    simp at hpcoeff
  have hφp : φ p ≠ 0 := by
    intro hf
    apply hp0
    apply hφ
    simpa using hf
  have hx0 : x ≠ 0 := by
    intro hxz
    apply hφp
    rw [← h, hxz]
    simp
  refine ⟨p,u,b,hp',by simpa using hu,?_⟩
  calc
    x⁻¹ * φ p = x⁻¹ * (x * φ u) := congrArg (fun z => x⁻¹ * z) h.symm
    _ = φ u := by field_simp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x y : E} {c b : F}

theorem MixLead.inv (hx : MixLead φ x 0 c) (hφ : Function.Injective φ) (hc : c ≠ 0) :
    MixLead φ x⁻¹ 0 c⁻¹ := by
  have he := MixLead.left c⁻¹ hx
  rw [inv_mul_cancel₀ hc] at he
  have hf := mix_lead_inv_one hφ he
  have h := MixLead.left c⁻¹ hf
  have hn : mixBase φ c⁻¹ ≠ 0 := (map_ne_zero_iff _ (mixBase φ).injective).mpr (inv_ne_zero hc)
  rw [mul_one,mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hn,mul_one] at h
  exact h

theorem MixLead.div (hx : MixLead φ x 0 c) (hy : MixLead φ y 0 b)
    (hφ : Function.Injective φ) (hb : b ≠ 0) : MixLead φ (x/y) 0 (c/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.times (hy.inv hφ hb)

theorem MixLead.base (φ : MvPolynomial (Fin n) F →+* E) (c : F) :
    MixLead φ (mixBase φ c) 0 c := MixLead.const φ c

theorem mix_small_right (hφ : Function.Injective φ) (hx : x ≠ 0)
    (hs : MixLead φ (y/x) 0 0) (c : F) :
    MixLead φ ((x-mixBase φ c*y)/(x-y)) 0 1 := by
  have h := (MixLead.one.sub (MixLead.left c hs)).div (MixLead.one.sub hs) hφ (by simp)
  simp only [mul_zero,sub_zero,div_one] at h
  rw [← div_div_div_cancel_right₀ hx _ _, sub_div, sub_div x y, div_self hx, mul_div_assoc]
  exact h

theorem mix_small_left (hφ : Function.Injective φ) (hy : y ≠ 0)
    (hs : MixLead φ (x/y) 0 0) (c : F) :
    MixLead φ ((x-mixBase φ c*y)/(x-y)) 0 c := by
  have h := (hs.sub (MixLead.base φ c)).div (hs.sub MixLead.one) hφ (by simp)
  simp only [zero_sub, neg_div_neg_eq,div_one] at h
  rw [← div_div_div_cancel_right₀ hy _ _, sub_div, sub_div x y, div_self hy, mul_div_cancel_right₀ _ hy]
  exact h

theorem mix_small_ne (hφ : Function.Injective φ) (hx : x ≠ 0)
    (hs : MixLead φ (y/x) 0 0) : x ≠ y := by
  rintro rfl
  rw [div_self hx] at hs
  exact zero_ne_one (hs.unique hφ MixLead.one)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x : E} {c : Fin n → F} {b : F}

def mixNode (φ : MvPolynomial (Fin n) F →+* E) (c : Fin n → F) (j : Fin n × Bool) :=
  if j.2 then φ (X j.1) else mixBase φ (c j.1) / φ (X j.1)

theorem mix_partner_small (hφ : Function.Injective φ) (c : Fin n → F) (i : Fin n) :
    MixLead φ (mixNode φ c (i,false)) 0 0 := by
  simpa only [mixNode, Bool.false_eq_true, if_false, div_eq_mul_inv, mul_zero] using
    MixLead.left (c i) (mix_inv_small hφ i)

theorem mixNode_ne (hφ : Function.Injective φ) (hc : ∀ i, c i ≠ 0) (j) :
    mixNode φ c j ≠ 0 := by
  unfold mixNode
  split
  · exact mix_X_ne hφ _
  · exact div_ne_zero ((map_ne_zero_iff _ (mixBase φ).injective).mpr (hc _)) (mix_X_ne hφ _)

theorem mix_small_square (hφ : Function.Injective φ) (hs : MixLead φ x 0 0) (hb : b ≠ 0) :
    x^2 ≠ mixBase φ b := by
  rw [sq]
  have h := hs.times hs
  rw [mul_zero] at h
  intro he
  rw [he] at h
  exact hb (h.unique hφ (MixLead.base φ b)).symm

theorem mixNode_edge (hφ : Function.Injective φ) (c : Fin n → F) (hb : b ≠ 0) (j) :
    mixNode φ c j ^ 2 ≠ mixBase φ b := by
  rcases j with ⟨i,u⟩
  cases u
  · exact mix_small_square hφ (mix_partner_small hφ c i) hb
  · change φ (X i) ^ 2 ≠ _
    have he := mix_small_square hφ (mix_inv_small hφ i) (inv_ne_zero hb)
    simpa only [inv_pow,map_inv₀, Ne,inv_inj] using he

theorem mix_partner_ratio (hφ : Function.Injective φ) (c : Fin n → F)
    {i j : Fin n} (h : i < j) :
    MixLead φ (mixNode φ c (i,false)/mixNode φ c (j,false)) 0 0 := by
  have he := MixLead.left (c i/c j) (mix_ratio_small hφ h)
  simp only [mul_zero,map_div₀] at he
  simp only [mixNode,Bool.false_eq_true,if_false]
  rw [div_div_div_comm, div_div_eq_mul_div, mul_div_assoc]
  exact he

theorem mix_cross_small (hφ : Function.Injective φ) (c : Fin n → F) (i j : Fin n) :
    MixLead φ (mixNode φ c (i,false)/mixNode φ c (j,true)) 0 0 := by
  change MixLead φ (_ / φ (X j)) 0 0
  rw [div_eq_mul_inv]
  simpa only [mul_zero] using (mix_partner_small hφ c i).times (mix_inv_small hφ j)

theorem mixNode_inj (hφ : Function.Injective φ) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (mixNode φ c) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  have hn := mixNode_ne hφ hc
  cases b <;> cases d
  · rcases lt_trichotomy i j with hij|hij|hij
    · exact (mix_small_ne hφ (hn _) (mix_partner_ratio hφ c hij) he.symm).elim
    · rw [hij]
    · exact (mix_small_ne hφ (hn _) (mix_partner_ratio hφ c hij) he).elim
  · exact (mix_small_ne hφ (hn _) (mix_cross_small hφ c i j) he.symm).elim
  · exact (mix_small_ne hφ (hn _) (mix_cross_small hφ c j i) he).elim
  · have hh : i = j := X_injective (hφ he)
    rw [hh]

theorem mixNode_pairs (hφ : Function.Injective φ) {t : F} (ht : t ≠ 0) (h1 : t ≠ 1)
    {ρ : Fin n → F} (hρ : ∀ i, ρ i ≠ 0) :
    MixPairs (mixNode φ (fun i => t/ρ i)) (mixBase φ ∘ ρ) (mixBase φ t) := by
  have hc (i) := div_ne_zero ht (hρ i)
  refine ⟨mixNode_inj hφ hc,?_,by simpa using (mixBase φ).injective.ne ht,
    by simpa using (mixBase φ).injective.ne h1,mixNode_edge hφ _ ht⟩
  intro i
  simp only [mixNode, if_true,Bool.false_eq_true,if_false,Function.comp_apply,
    mul_div_cancel₀ _ (mix_X_ne hφ i), ← map_mul, mul_div_cancel₀ _ (hρ i)]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {c ρ : Fin n → F} {q t : F}

theorem mixCoord_lead (hφ : Function.Injective φ) (c : Fin n → F) (i : Fin n) :
    MixLead φ (mixCoord (mixNode φ c) i) (toLex (Finsupp.single i 1)) 1 := by
  have he := ((mix_X_bound i).intoMix φ).plus ((mix_partner_small hφ c i).above (mix_X_pos i))
  rw [add_zero] at he
  exact he

def mixAction (w : F) (v : Bool) := if v then w else w⁻¹

theorem mixCoord_changed (hφ : Function.Injective φ)
    (L : MixPairs (mixNode φ c) (mixBase φ ∘ ρ) (mixBase φ t))
    (hq : q ≠ 0) (j : Fin n × Bool) (w : F)
    (hw : (ρ j.1 = t ∧ w = q⁻¹) ∨ (ρ j.1 = q⁻¹ ∧ w = t)) (i : Fin n) :
    MixLead φ (mixCoord (mixChange (mixNode φ c) (mixBase φ q) j (mixBase φ w)) i)
      (toLex (Finsupp.single i 1)) (Function.update (1 : Fin n → F) j.1 (mixAction w j.2) i) := by
  have hq' := (map_ne_zero_iff _ (mixBase φ).injective).mpr hq
  have hw' : ((mixBase φ ∘ ρ) j.1 = mixBase φ t ∧ mixBase φ w = (mixBase φ q)⁻¹) ∨
      ((mixBase φ ∘ ρ) j.1 = (mixBase φ q)⁻¹ ∧ mixBase φ w = mixBase φ t) := by
    simpa only [Function.comp_apply, ← map_inv₀, (mixBase φ).injective.eq_iff] using hw
  have hne : mixBase φ w ≠ 0 := by
    rcases hw' with h|h
    · rw [h.2]; exact inv_ne_zero hq'
    · rw [h.2]; exact L.t0
  have he := mixChange_partner L hq' j _ hw'
  have hu : mixBase φ q * (mixNode φ c j)⁻¹ =
      mixBase φ w⁻¹ * mixNode φ c (mixOther j) := by
    rw [map_inv₀, ← he, inv_mul_cancel_left₀ hne]
  by_cases hi : i = j.1
  · subst i
    have hc : mixCoord (mixChange (mixNode φ c) (mixBase φ q) j (mixBase φ w)) j.1 =
        mixBase φ (mixAction w j.2) * mixNode φ c (j.1,true) +
        mixBase φ (mixAction w (!j.2)) * mixNode φ c (j.1,false) := by
      rw [mixCoord, mixChange, hu]
      rcases j with ⟨k,v⟩
      cases v <;> simp [mixAction,mixOther,Function.update]
    rw [hc,Function.update_self]
    have hb := (MixLead.left (mixAction w j.2) ((mix_X_bound j.1).intoMix φ)).plus
      ((MixLead.left (mixAction w (!j.2)) (mix_partner_small hφ c j.1)).above (mix_X_pos _))
    rw [mul_one, add_zero] at hb
    exact hb
  · have hb (v : Bool) : mixChange (mixNode φ c) (mixBase φ q) j (mixBase φ w) (i,v) =
        mixNode φ c (i,v) := by
      rw [mixChange,Function.update_of_ne (show (i,v) ≠ mixOther j from
        fun h => hi (congrArg Prod.fst h)),Function.update_of_ne (show (i,v) ≠ j from
        fun h => hi (congrArg Prod.fst h))]
    rw [mixCoord, hb, hb, Function.update_of_ne hi]
    exact mixCoord_lead hφ c i

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {c : Fin n → F}

def mixAhead (x y : Fin n × Bool) : Prop :=
  if x.2 then y.2 = true ∧ y.1 < x.1 else y.2 = true ∨ x.1 < y.1

open scoped Classical in
theorem mixNode_ratio (hφ : Function.Injective φ) (hc : ∀ i, c i ≠ 0)
    (ρ : Fin n → F) {x y : Fin n × Bool} (h : y ≠ x) :
    MixLead φ ((mixNode φ c x - mixBase φ (ρ y.1) * mixNode φ c y) /
      (mixNode φ c x - mixNode φ c y)) 0 (if mixAhead x y then ρ y.1 else 1) := by
  have hn := mixNode_ne hφ hc
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  cases u <;> cases v <;> simp only [mixAhead, Bool.false_eq_true, if_true, if_false,
    false_or, true_or, true_and, false_and]
  · have hi : j ≠ i := fun e => h (by rw [e])
    rcases hi.lt_or_gt with hj|hj
    · rw [if_neg hj.not_gt]
      exact mix_small_right hφ (hn _) (mix_partner_ratio hφ c hj) _
    · rw [if_pos hj]
      exact mix_small_left hφ (hn _) (mix_partner_ratio hφ c hj) _
  · exact mix_small_left hφ (hn _) (mix_cross_small hφ c i j) _
  · exact mix_small_right hφ (hn _) (mix_cross_small hφ c j i) _
  · exact mix_ratio_bound hφ (show j ≠ i from fun e => h (by rw [e])) _

open scoped Classical in
theorem mixNode_weight (hφ : Function.Injective φ) (hc : ∀ i, c i ≠ 0)
    (ρ : Fin n → F) (x : Fin n × Bool) :
    MixLead φ (mixWeight univ (mixNode φ c) (pairRho (mixBase φ ∘ ρ)) x) 0
      ((1-ρ x.1) * ∏ j, if mixAhead x j then ρ j.1 else 1) := by
  rw [mixWeight, ← mul_prod_erase univ (fun j => if mixAhead x j then ρ j.1 else 1)
    (mem_univ x), if_neg (show ¬mixAhead x x by cases x with
      | mk i v => cases v <;> simp [mixAhead]), one_mul]
  exact (MixLead.one.sub (MixLead.base φ (ρ x.1))).times
    (MixLead.prod fun j hj => mixNode_ratio hφ hc ρ (mem_erase.mp hj).1)

open scoped Classical in
theorem mixAhead_pos (ρ : Fin n → F) (i : Fin n) :
    (∏ j, if mixAhead (i,true) j then ρ j.1 else 1) = ∏ j ∈ Iio i, ρ j := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, mixAhead, if_true, true_and, Bool.false_eq_true, false_and,
    if_false, mul_one]
  rw [← prod_filter]
  congr 1
  ext j
  simp

open scoped Classical in
theorem mixAhead_neg (ρ : Fin n → F) (hρ : ∀ i, ρ i ≠ 0) (i : Fin n) :
    (∏ j, if mixAhead (i,false) j then ρ j.1 else 1) =
      (∏ j, ρ j)^2 / (ρ i * ∏ j ∈ Iio i, ρ j) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, mixAhead, Bool.false_eq_true, if_false, true_or,
    false_or, if_true, prod_mul_distrib]
  have hl : (∏ j ∈ Iio i, ρ j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hρ j
  rw [eq_div_iff (mul_ne_zero (hρ i) hl), sq, mul_assoc]
  congr 1
  have he : (∏ j ∈ Iio i, ρ j) = ∏ j, if j < i then ρ j else 1 := by
    rw [← prod_filter]
    congr 1
    ext j
    simp
  rw [he, ← mul_assoc, mul_comm _ (ρ i), mul_assoc, ← prod_mul_distrib,
    ← mul_prod_erase univ ρ (mem_univ i)]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [lt_self_iff_false, if_false,one_mul]
  refine prod_congr rfl fun j hj => ?_
  rcases (mem_erase.mp hj).1.lt_or_gt with hj|hj <;> simp [hj,hj.not_gt]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {n : ℕ} {F E : Type*} [Field F] [Field E]
    {φ : MvPolynomial (Fin n) F →+* E} {x : E} {q t : F}

theorem mixBoundary_small (hφ : Function.Injective φ) (hq : q ≠ 0) (ht : t ≠ 0)
    (hs : MixLead φ x 0 0) (b : Fin 4 → F) :
    MixLead φ (mixBoundary (mixBase φ q) (mixBase φ t)
      (mixBase φ (b 0)) (mixBase φ (b 1)) (mixBase φ (b 2)) (mixBase φ (b 3)) x)
      0 ((∏ i, b i)/(t*q)) := by
  have hn := fun i => hs.sub (MixLead.base φ (b i))
  have hs2 : MixLead φ (x^2) 0 0 := by simpa [sq] using hs.times hs
  have hd := fun r => hs2.sub (MixLead.base φ r)
  have he := (((hn 0).times (hn 1)).times (hn 2)).times (hn 3)
  rw [mixBoundary, Fin.prod_univ_four]
  simpa using he.div ((hd t).times (hd q)) hφ (by simp [ht,hq])

theorem mixBoundary_inv (q t b₀ b₁ b₂ b₃ x : E) (hx : x ≠ 0) :
    mixBoundary q t b₀ b₁ b₂ b₃ x =
      ((1-b₀*x⁻¹)*(1-b₁*x⁻¹)*(1-b₂*x⁻¹)*(1-b₃*x⁻¹)) /
      ((1-t*(x⁻¹)^2)*(1-q*(x⁻¹)^2)) := by
  rw [mixBoundary, ← div_div_div_cancel_right₀ (pow_ne_zero 4 hx) _ _]
  congr 1 <;> field_simp

theorem mixBoundary_large (hφ : Function.Injective φ) (hx : x ≠ 0)
    (hs : MixLead φ x⁻¹ 0 0) (q t : F) (b : Fin 4 → F) :
    MixLead φ (mixBoundary (mixBase φ q) (mixBase φ t)
      (mixBase φ (b 0)) (mixBase φ (b 1)) (mixBase φ (b 2)) (mixBase φ (b 3)) x) 0 1 := by
  have hn := fun i => MixLead.one.sub (MixLead.left (b i) hs)
  have hs2 : MixLead φ ((x⁻¹)^2) 0 0 := by simpa [sq] using hs.times hs
  have hd := fun r => MixLead.one.sub (MixLead.left r hs2)
  have he := (((hn 0).times (hn 1)).times (hn 2)).times (hn 3)
  rw [mixBoundary_inv _ _ _ _ _ _ _ hx]
  simpa only [mul_zero,sub_zero,mul_one,div_one] using he.div ((hd t).times (hd q)) hφ (by simp)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E]
  {q t : F}

theorem changeL_shifted (φ : F →+* E) (p : ℕ → F) (z w : AddMonoidAlgebra F ℤ)
    (f : MvPolynomial ℕ F) :
    changeL φ (shifted p z w f) = shifted (fun k => φ (p k)) (changeL φ z) (changeL φ w)
      (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [shifted, changeL_lc]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
      rw [map_mul,map_mul,hf, map_mul, map_mul, map_X, shifted_X, shifted_X]
      simp only [map_add,map_pow,changeL_deleted,map_X]

theorem changeL_shiftDiff (φ : F →+* E) (p : ℕ → F)
    (f : MvPolynomial ℕ F) :
    changeL φ (shiftDiff q p f) =
      shiftDiff (φ q) (fun k => φ (p k)) (MvPolynomial.map φ f) := by
  have heval (g : MvPolynomial ℕ F) :
      φ (eval (fun k => p (k+1)) g) =
        eval (fun k => φ (p (k+1))) (MvPolynomial.map φ g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g h ih jh => simp [ih, jh]
    | mul_X g i ih => simp [ih]
  simp only [shiftDiff, map_sub, changeL_shifted, changeL_lc, changeL_lp, heval,map_mul,map_inv₀]

theorem changeL_differenceNumer (φ : F →+* E) (hq : q ≠ 0)
    (p : ℕ → F) (f : MvPolynomial ℕ F) :
    changeL φ (differenceNumer hq p f) =
      differenceNumer (by rw [← map_zero φ]; exact φ.injective.ne hq) (fun k => φ (p k)) (MvPolynomial.map φ f) := by
  symm
  apply differenceNumer_unique
  have hs := congrArg (changeL φ) (differenceNumer_spec hq p f)
  have hpole : changeL φ (poleFactor q) = poleFactor (φ q) := by
    simp only [poleFactor,map_sub,map_one,map_mul,map_pow,changeL_lc,changeL_lp]
  rw [map_mul, hpole, changeL_shiftDiff] at hs
  exact hs

variable [CharZero F] [CharZero E]

theorem map_wardOperator (φ : F →+* E) (hq : q ≠ 0) (hq' : φ q ≠ 0)
    (ht : t ≠ 0) (h1 : t ≠ 1) (T : F) (b : AddMonoidAlgebra F ℤ)
    (f : MvPolynomial ℕ F) :
    MvPolynomial.map φ (wardOperator hq t T b f) =
      wardOperator hq' (φ t) (φ T) (changeL φ b) (MvPolynomial.map φ f) := by
  apply MvPolynomial.funext_set (fun _ => Set.range φ)
    (fun _ => Set.infinite_range_of_injective φ.injective)
  intro x hx
  have hc (k : ℕ) : ∃ a : F, φ a = x k := hx k (Set.mem_univ _)
  choose yy hyy using hc
  have hxeq : x = fun k => φ (yy k) := (_root_.funext hyy).symm
  have hpi : powerInput x = fun k => φ (powerInput yy k) := by
    funext k
    cases k <;> simp [powerInput, hxeq]
  have heval (g : MvPolynomial ℕ F) :
      eval x (MvPolynomial.map φ g) = φ (eval yy g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [hxeq]
    | add g h ih jh => simp [ih, jh]
    | mul_X g i ih => simp only [map_mul, ih, map_X,eval_X,hyy]
  rw [heval, eval_wardOperator, eval_wardOperator]
  simp only [wardD, changeL_modes φ ht h1, map_mul, changeL_differenceNumer φ hq, hpi]

end
end BCMacdonald.Ward
