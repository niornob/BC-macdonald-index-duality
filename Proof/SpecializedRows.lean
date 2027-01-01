import Proof.Restrictions

/-! Polynomial parameters in the order T, b₀, b₁, b₂, b₃. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E] {q t s : K}
    {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

abbrev ParamRing (K : Type*) [Field K] := MvPolynomial (Fin 5) K

def paramEval (φ : K →+* F) (T : F) (b : Fin 4 → F) : ParamRing K →+* F :=
  eval₂Hom φ ![T,b 0,b 1,b 2,b 3]

theorem paramEval_C (φ : K →+* F) (T : F) (b : Fin 4 → F) (x : K) :
    paramEval φ T b (C x) = φ x := by simp [paramEval]

theorem paramEval_X (φ : K →+* F) (T : F) (b : Fin 4 → F) (i : Fin 5) :
    paramEval φ T b (X i) = ![T,b 0,b 1,b 2,b 3] i := by simp [paramEval]

def paramOmega (t : K) : ParamRing K :=
  X 0 ^ 2 * (X 1 * X 2 * X 3 * X 4) * C ((t^2)⁻¹)

theorem paramOmega_eval (φ : K →+* F) (T : F) (b : Fin 4 → F) (t : K) :
    paramEval φ T b (paramOmega t) = tupleOmega (φ t) T b := by
  simp only [paramOmega,map_mul,map_pow,paramEval_X,paramEval_C,map_inv₀,
    tupleOmega,boundaryOmega,div_eq_mul_inv]
  rfl

def paramDen (q t : K) (i : ColShape) : ParamRing K :=
  ∏ a ∈ diagramCells i.row i.size, (1-paramOmega t * C (boxWeight q t a))

theorem paramDen_eval (φ : K →+* F) (T : F) (b : Fin 4 → F) (q t : K) (i : ColShape) :
    paramEval φ T b (paramDen q t i) =
      boxDen (φ q) (φ t) (tupleOmega (φ t) T b) (diagramCells i.row i.size) := by
  simp only [paramDen,map_prod,map_sub,map_one,map_mul,paramOmega_eval,paramEval_C,
    boxWeight,map_pow,map_inv₀,boxDen]

theorem paramDen_ne (φ : K →+* F) (hq : q ≠ 0) (ht : t ≠ 0)
    (ho : tupleOmega (φ t) T b ∉ φ.fieldRange) (i : ColShape) :
    paramEval φ T b (paramDen q t i) ≠ 0 := by
  rw [paramDen_eval, boxDen]
  refine prod_ne_zero_iff.mpr fun a _ => ?_
  have hq' := (map_ne_zero_iff _ φ.injective).mpr hq
  have ht' := (map_ne_zero_iff _ φ.injective).mpr ht
  rw [boxFactorAt_scale hq' ht']
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq') (pow_ne_zero _ (inv_ne_zero ht')))
    (boxFactorAt_ne (φ.mem_fieldRange_self q) (φ.mem_fieldRange_self t) ho a)

theorem paramEval_generic (j : ParamRing K →+* F) :
    paramEval (j.comp C) (j (X 0)) (fun l : Fin 4 => j (X l.succ)) = j := by
  apply MvPolynomial.ringHom_ext
  · intro x; rw [paramEval_C]; rfl
  · intro i; rw [paramEval_X]; fin_cases i <;> rfl

theorem paramOmega_outside (φ : K →+* F) (ht : t ≠ 0)
    (hj : Function.Injective (paramEval φ T b)) :
    tupleOmega (φ t) T b ∉ φ.fieldRange := by
  intro ho
  obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp ho
  have hh : paramOmega t = C x := hj (by rw [paramOmega_eval,paramEval_C,hx])
  have he (r : K) := congrArg (paramEval (RingHom.id K) r (fun _ => 1)) hh
  simp only [paramOmega_eval,paramEval_C,tupleOmega,boundaryOmega,RingHom.id_apply,
    mul_one] at he
  have h0 := he 0
  have h1 := he 1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h0
  exact (div_ne_zero (one_ne_zero : (1:K) ≠ 0) (pow_ne_zero 2 ht))
    (by simpa only [one_pow] using h1.trans h0.symm)

end
end BCMacdonald.Ward

/-! To identify a specialization it suffices to transport tests over
the ground field, since those tests give D on the lifted basis. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E] {q t s : K}
    {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

variable [CharZero K] [CharZero F]

omit [CharZero K] in
theorem ground_tests_D (φ : K →+* F) (hq : φ q ≠ 0) (t T : F)
    (a : AddMonoidAlgebra F ℤ) (M : MvPolynomial ℕ F →ₗ[F] F)
    (hr : ∀ r : ℕ, 0 < r → ∀ g, M (polynomialRow (φ q) t T a r (MvPolynomial.map φ g)) = 0)
    (p : MvPolynomial ℕ K) : M (wardOperator hq t T a (MvPolynomial.map φ p)) = 0 := by
  obtain ⟨l,hl⟩ := wardD_rows_over φ (u := q) rfl hq p
  let row := fun v : ℕ × MvPolynomial ℕ K =>
    polynomialRow (φ q) t T a (v.1+1) (MvPolynomial.map φ v.2)
  have he : wardOperator hq t T a (MvPolynomial.map φ p) = (l.map row).sum := by
    apply MvPolynomial.funext
    intro x
    rw [eval_wardOperator,hl]
    clear hl
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,map_add,← ih]
      simp only [row, eval_polynomialRow]
  rw [he]
  clear hl he
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.sum_cons,map_add,ih,add_zero]
    exact hr _ (Nat.succ_pos _) _

theorem ground_tests_unique (φ : K →+* F) (ha : AlgebraicIndependent ℚ ![q,t])
    (ho : tupleOmega (φ t) T b ∉ φ.fieldRange) (H : HasRows (φ q) (φ t) T b)
    (M : MvPolynomial ℕ F →ₗ[F] F) (h1 : M 1 = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ g, M (polynomialRow (φ q) (φ t) T
      (fourNumerL (b 0) (b 1) (b 2) (b 3)) r (MvPolynomial.map φ g)) = 0) :
    M = rowsAt H := by
  classical
  have ha' := independent_field_map φ ha
  have hq : φ q ≠ 0 := ha'.ne_zero 0
  have ht : φ t ≠ 0 := ha'.ne_zero 1
  have hq1 : φ q ≠ 1 := trans_ne_one (ha'.transcendental 0)
  have ht1 : φ t ≠ 1 := trans_ne_one (ha'.transcendental 1)
  have hd (i : ColShape) (hi : i ≠ 0) :
      boxEigen (φ q) (φ t) (tupleOmega (φ t) T b) i.row i.size ≠ 0 :=
    boxEigen_generic ha' hq1 ht1 (φ.mem_fieldRange_self q) (φ.mem_fieldRange_self t)
      ho ⟨_,i.origin hi⟩
  obtain ⟨h0,A,B⟩ := monicP_records ha'
  have hL := rowsAt_spec H
  refine (existsUnique_wardD hq ht ht1 T (b 0) (b 1) (b 2) (b 3) A B h0 hd).unique
    ⟨h1,?_⟩ ⟨hL.1, annihilates_operator hq _ _ _ _ hL.2⟩
  let D := wardOperator hq (φ t) T (fourNumerL (b 0) (b 1) (b 2) (b 3))
  have hz : M.comp D = 0 := by
    apply (monicP ha').ext
    intro i
    rw [← map_monicP φ ha, LinearMap.comp_apply, LinearMap.zero_apply]
    exact ground_tests_D φ hq _ _ _ M hr _
  exact fun f => DFunLike.congr_fun hz f

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E]

inductive RowTogether (φ : K →+* F) (ψ : K →+* E) (D : F → E → Prop) :
    MvPolynomial ℕ F → MvPolynomial ℕ E → Prop
  | lift (p : MvPolynomial ℕ K) : RowTogether φ ψ D (MvPolynomial.map φ p) (MvPolynomial.map ψ p)
  | add {p p' r r'} : RowTogether φ ψ D p p' → RowTogether φ ψ D r r' →
      RowTogether φ ψ D (p+r) (p'+r')
  | scale {a b p p'} (ha : D a b) (h : RowTogether φ ψ D p p') :
      RowTogether φ ψ D (C a * p) (C b * p')

theorem RowTogether.step {φ : K →+* F} {ψ : K →+* E} {D : F → E → Prop}
    {p : MvPolynomial ℕ F} {p' : MvPolynomial ℕ E}
    (h : RowTogether φ ψ D p p') (i : ℕ) :
    RowTogether φ ψ D (p * X i) (p' * X i) := by
  induction h generalizing i with
  | lift p =>
      simpa only [map_mul, map_X] using (RowTogether.lift (p * X i) :
        RowTogether φ ψ D (MvPolynomial.map φ (p * X i)) (MvPolynomial.map ψ (p * X i)))
  | add hp hq ihp ihq => rw [add_mul, add_mul]; exact (ihp i).add (ihq i)
  | scale ha hp ih =>
      rw [mul_assoc, mul_assoc]
      exact .scale ha (ih i)

theorem assign_row_parameters_together (φ : K →+* F) (ψ : K →+* E)
    {D : F → E → Prop} (v : Fin 5 → F) (v' : Fin 5 → E)
    (hv : ∀ i, D (v i) (v' i)) (w : MvPolynomial (ℕ ⊕ Fin 5) K) :
    ∃ p p', RowTogether φ ψ D p p' ∧
      (∀ x, eval x p = eval (Sum.elim x v) (MvPolynomial.map φ w)) ∧
      (∀ x, eval x p' = eval (Sum.elim x v') (MvPolynomial.map ψ w)) := by
  induction w using MvPolynomial.induction_on with
  | C a =>
      exact ⟨_,_,.lift (C a),fun _ => by simp,fun _ => by simp⟩
  | add f g hf hg =>
      obtain ⟨p,p',hp,ep,ep'⟩ := hf
      obtain ⟨r,r',hr,er,er'⟩ := hg
      exact ⟨p+r,p'+r',hp.add hr,fun x => by simp only [map_add, ep, er],
        fun x => by simp only [map_add, ep', er']⟩
  | mul_X f i hf =>
      obtain ⟨p,p',hp,ep,ep'⟩ := hf
      cases i with
      | inl i =>
          exact ⟨p*X i,p'*X i,hp.step i,fun x => by simp [ep],fun x => by simp [ep']⟩
      | inr i =>
          exact ⟨C (v i)*p,C (v' i)*p',.scale (hv i) hp,
            fun x => by simp [ep, mul_comm], fun x => by simp [ep', mul_comm]⟩

theorem polynomialRow_together (φ : K →+* F) (ψ : K →+* E)
    [CharZero K] [CharZero F] [CharZero E]
    {D : F → E → Prop} {q t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {T a b c d : F} {T' a' b' c' d' : E}
    (hT : D T T') (ha : D a a') (hb : D b b') (hc : D c c') (hd : D d d')
    (r : ℕ) (f : MvPolynomial ℕ K) :
    RowTogether φ ψ D
      (polynomialRow (φ q) (φ t) T (fourNumerL a b c d) r (MvPolynomial.map φ f))
      (polynomialRow (ψ q) (ψ t) T' (fourNumerL a' b' c' d') r (MvPolynomial.map ψ f)) := by
  obtain ⟨w,hw⟩ := rowModel_exists q t r f
  let v : Fin 5 → F := ![T,a,b,c,d]
  let v' : Fin 5 → E := ![T',a',b',c',d']
  have hv : ∀ i, D (v i) (v' i) := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨p,p',hpair,ep,ep'⟩ := assign_row_parameters_together φ ψ v v' hv w
  have hF : p = polynomialRow (φ q) (φ t) T (fourNumerL a b c d) r (MvPolynomial.map φ f) := by
    apply MvPolynomial.funext
    intro x
    calc
      eval x p = eval (Sum.elim x v) (MvPolynomial.map φ w) := ep x
      _ = wardRow (powerInput x) (φ q) (φ t) T
          (fourNumerL a b c d) r (MvPolynomial.map φ f) := by
            simpa using (hw.map φ ht ht1) (Sum.elim x v)
      _ = eval x (polynomialRow (φ q) (φ t) T (fourNumerL a b c d) r (MvPolynomial.map φ f)) :=
        (eval_polynomialRow _ _ _ _ _ _ _).symm
  have hE : p' = polynomialRow (ψ q) (ψ t) T' (fourNumerL a' b' c' d') r (MvPolynomial.map ψ f) := by
    apply MvPolynomial.funext
    intro x
    calc
      eval x p' = eval (Sum.elim x v') (MvPolynomial.map ψ w) := ep' x
      _ = wardRow (powerInput x) (ψ q) (ψ t) T'
          (fourNumerL a' b' c' d') r (MvPolynomial.map ψ f) := by
            simpa using (hw.map ψ ht ht1) (Sum.elim x v')
      _ = eval x (polynomialRow (ψ q) (ψ t) T' (fourNumerL a' b' c' d') r (MvPolynomial.map ψ f)) :=
        (eval_polynomialRow _ _ _ _ _ _ _).symm
  rw [← hF, ← hE]
  exact hpair

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

variable {R F E : Type*} [CommRing R] [Field F] [Field E]
variable {j : R →+* F} {φ : R →+* E} {x : F} {y : E}

def SpecAt (j : R →+* F) (φ : R →+* E) (x : F) (y : E) : Prop :=
  ∃ p d : R, φ d ≠ 0 ∧ x * j d = j p ∧ y * φ d = φ p

theorem SpecAt.clear (h : SpecAt j φ x y) (hj : Function.Injective j)
    {p d : R} (e : x * j d = j p) : y * φ d = φ p := by
  obtain ⟨u,v,hv,ef,ea⟩ := h
  have he : u*d = p*v := by
    apply hj
    calc
      j (u*d) = j u * j d := map_mul _ _ _
      _ = (x*j v) * j d := by rw [ef]
      _ = (x*j d) * j v := by ring
      _ = j p * j v := by rw [e]
      _ = j (p*v) := (map_mul _ _ _).symm
  apply mul_right_cancel₀ hv
  calc
    (y*φ d)*φ v = (y*φ v)*φ d := by ring
    _ = φ u * φ d := by rw [ea]
    _ = φ (u*d) := (map_mul _ _ _).symm
    _ = φ (p*v) := by rw [he]
    _ = φ p * φ v := map_mul _ _ _

theorem SpecAt.unique (h : SpecAt j φ x y) (hj : Function.Injective j)
    {z : E} (k : SpecAt j φ x z) : y = z := by
  obtain ⟨p,d,hd,ek,ea⟩ := k
  have eh := h.clear hj ek
  apply mul_right_cancel₀ hd
  exact eh.trans ea.symm

theorem specAt_map (j : R →+* F) (φ : R →+* E) (a : R) :
    SpecAt j φ (j a) (φ a) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem specAt_one (j : R →+* F) (φ : R →+* E) : SpecAt j φ 1 1 := by
  simpa using specAt_map j φ (1:R)

theorem specAt_zero (j : R →+* F) (φ : R →+* E) : SpecAt j φ 0 0 := by
  simpa using specAt_map j φ (0:R)

theorem SpecAt.add {z : F} {w : E} (h : SpecAt j φ x y) (k : SpecAt j φ z w) :
    SpecAt j φ (x+z) (y+w) := by
  obtain ⟨p,d,hd,ef,ev⟩ := h
  obtain ⟨q,e,he,eg,ew⟩ := k
  refine ⟨p*e+q*d,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · rw [map_mul,map_add]
    calc
      (x+z) * (j d * j e) = (x*j d)*j e + (z*j e)*j d := by ring
      _ = j p*j e + j q*j d := by rw [ef,eg]
      _ = j (p*e) + j (q*d) := by rw [← map_mul, ← map_mul]
  · rw [map_mul,map_add]
    calc
      (y+w) * (φ d * φ e) = (y*φ d)*φ e + (w*φ e)*φ d := by ring
      _ = φ p*φ e + φ q*φ d := by rw [ev,ew]
      _ = φ (p*e) + φ (q*d) := by rw [← map_mul, ← map_mul]

theorem SpecAt.mul {z : F} {w : E} (h : SpecAt j φ x y) (k : SpecAt j φ z w) :
    SpecAt j φ (x*z) (y*w) := by
  obtain ⟨p,d,hd,ef,ev⟩ := h
  obtain ⟨q,e,he,eg,ew⟩ := k
  refine ⟨p*q,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · rw [map_mul]
    calc
      (x*z) * (j d * j e) = (x*j d) * (z*j e) := by ring
      _ = j p * j q := by rw [ef,eg]
      _ = j (p*q) := (map_mul _ _ _).symm
  · rw [map_mul]
    calc
      (y*w) * (φ d * φ e) = (y*φ d) * (w*φ e) := by ring
      _ = φ p * φ q := by rw [ev,ew]
      _ = φ (p*q) := (map_mul _ _ _).symm

end
end BCMacdonald.Ward

/-! A specialization of polynomial inputs must carry the row solution
as well. The assignment on the parameter ring need not be injective
at the target. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E] {q t s : K}
    {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

theorem RowTogether.spec {R : Type*} [CommRing R] {j : R →+* F} {v : R →+* E}
    {φ : K →+* F} {ψ : K →+* E}
    {p : MvPolynomial ℕ F} {r : MvPolynomial ℕ E}
    (h : RowTogether φ ψ (SpecAt j v) p r)
    {L : MvPolynomial ℕ F →ₗ[F] F} {M : MvPolynomial ℕ E →ₗ[E] E}
    (hw : ∀ g, SpecAt j v (L (MvPolynomial.map φ g)) (M (MvPolynomial.map ψ g))) :
    SpecAt j v (L p) (M r) := by
  induction h with
  | lift g => exact hw g
  | add hp hr a d => rw [map_add,map_add]; exact a.add d
  | scale ha hp a =>
    rw [← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact ha.mul a

theorem paramSpec_X (φ : K →+* F) (ψ : K →+* E) (T : F) (U : E)
    (b : Fin 4 → F) (c : Fin 4 → E) (i : Fin 5) :
    SpecAt (paramEval φ T b) (paramEval ψ U c) (![T,b 0,b 1,b 2,b 3] i)
      (![U,c 0,c 1,c 2,c 3] i) := by
  rw [← paramEval_X φ,← paramEval_X ψ]
  exact specAt_map _ _ _

variable [CharZero K] [CharZero E] [CharZero F]

theorem paramSpec_identify (φ : K →+* F) (ψ : K →+* E) (ha : AlgebraicIndependent ℚ ![q,t])
    (hj : Function.Injective (paramEval φ T b))
    (ho : tupleOmega (ψ t) U c ∉ ψ.fieldRange)
    (H : HasRows (φ q) (φ t) T b) (H' : HasRows (ψ q) (ψ t) U c)
    {M : MvPolynomial ℕ E →ₗ[E] E}
    (hw : ∀ g, SpecAt (paramEval φ T b) (paramEval ψ U c)
      (rowsAt H (MvPolynomial.map φ g)) (M (MvPolynomial.map ψ g))) :
    M = rowsAt H' := by
  apply ground_tests_unique ψ ha ho H'
  · have h := hw 1
    rw [map_one (MvPolynomial.map φ), map_one (MvPolynomial.map ψ),(rowsAt_spec H).1] at h
    exact h.unique hj (specAt_one _ _)
  intro r hr g
  have hp := paramSpec_X φ ψ T U b c
  have he : RowTogether φ ψ (SpecAt (paramEval φ T b) (paramEval ψ U c))
      (polynomialRow (φ q) (φ t) T (fourNumerL (b 0) (b 1) (b 2) (b 3)) r (MvPolynomial.map φ g))
      (polynomialRow (ψ q) (ψ t) U (fourNumerL (c 0) (c 1) (c 2) (c 3)) r (MvPolynomial.map ψ g)) :=
    polynomialRow_together φ ψ (q := q) (t := t) (ha.ne_zero 1) (trans_ne_one (ha.transcendental 1))
      (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) r g
  have hl := he.spec hw
  rw [(rowsAt_spec H).2 r hr] at hl
  exact hl.unique hj (specAt_zero _ _)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

theorem specAt_ground {K F E R ι : Type*} [Field K] [Field F] [Field E] [CommRing R]
    (φ : K →+* F) (ψ : K →+* E) (j : R →+* F) (v : R →+* E)
    (hc : ∀ a : K, SpecAt j v (φ a) (ψ a))
    (B : Module.Basis ι K (MvPolynomial ℕ K))
    {L : MvPolynomial ℕ F →ₗ[F] F} {M : MvPolynomial ℕ E →ₗ[E] E}
    (hb : ∀ i, SpecAt j v (L (MvPolynomial.map φ (B i)))
      (M (MvPolynomial.map ψ (B i))))
    (p : MvPolynomial ℕ K) :
    SpecAt j v (L (MvPolynomial.map φ p)) (M (MvPolynomial.map ψ p)) := by
  classical
  let c := B.repr p
  have hp : p = ∑ i ∈ c.support, c i • B i := by
    calc
      p = B.repr.symm c := by simp [c]
      _ = Finsupp.linearCombination K B c := B.repr_symm_apply _
      _ = _ := by rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  have map_smul_left (a : K) (f : MvPolynomial ℕ K) :
      MvPolynomial.map φ (a • f) = φ a • MvPolynomial.map φ f := by
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  have map_smul_right (a : K) (f : MvPolynomial ℕ K) :
      MvPolynomial.map ψ (a • f) = ψ a • MvPolynomial.map ψ f := by
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  have hmapL : MvPolynomial.map φ p =
      ∑ i ∈ c.support, φ (c i) • MvPolynomial.map φ (B i) := by
    rw [hp, map_sum]
    exact sum_congr rfl fun i hi => map_smul_left (c i) (B i)
  have hmapM : MvPolynomial.map ψ p =
      ∑ i ∈ c.support, ψ (c i) • MvPolynomial.map ψ (B i) := by
    rw [hp, map_sum]
    exact sum_congr rfl fun i hi => map_smul_right (c i) (B i)
  have hL : L (MvPolynomial.map φ p) =
      ∑ i ∈ c.support, φ (c i) * L (MvPolynomial.map φ (B i)) := by
    rw [hmapL, map_sum]
    simp only [L.map_smul, smul_eq_mul]
  have hM : M (MvPolynomial.map ψ p) =
      ∑ i ∈ c.support, ψ (c i) * M (MvPolynomial.map ψ (B i)) := by
    rw [hmapM, map_sum]
    simp only [M.map_smul, smul_eq_mul]
  have hterms (i : ι) :
      SpecAt j v (φ (c i) * L (MvPolynomial.map φ (B i)))
        (ψ (c i) * M (MvPolynomial.map ψ (B i))) :=
    (hc (c i)).mul (hb i)
  have hsum (s : Finset ι) :
      SpecAt j v (∑ i ∈ s, φ (c i) * L (MvPolynomial.map φ (B i)))
        (∑ i ∈ s, ψ (c i) * M (MvPolynomial.map ψ (B i))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using specAt_zero j v
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (hterms i).add ih
  rw [hL, hM]
  exact hsum c.support

end
end BCMacdonald.Ward

/-! Bring the box-cleared witness down from the image subfield to
the original coefficient field. No specialization has yet occurred. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E] {q t s : K}
    {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

theorem paramEval_range (φ : K →+* F) (T : F) (b : Fin 4 → F)
    (w : MvPolynomial (Fin 5) φ.fieldRange) :
    aeval ![T,b 0,b 1,b 2,b 3] w ∈ (paramEval φ T b).range := by
  let D := (paramEval φ T b).range
  induction w using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp a.property
    rw [aeval_C]
    exact ⟨C x,(paramEval_C φ T b x).trans hx⟩
  | add p r hp hr => rw [map_add]; exact D.add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    exact D.mul_mem hp ⟨X i,paramEval_X φ T b i⟩

variable [CharZero K] [CharZero F]

theorem param_witness (φ : K →+* F) (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (ho : tupleOmega (φ t) T b ∉ φ.fieldRange) (H : HasRows (φ q) (φ t) T b)
    (i : ColShape) (x : ℕ → K) :
    ∃ p : ParamRing K,
      rowsAt H (MvPolynomial.map φ (translateP x (monicP ha i))) *
        paramEval φ T b (paramDen q t i) = paramEval φ T b p := by
  let y : ℕ → φ.fieldRange := fun j => ⟨φ (x j),φ.mem_fieldRange_self (x j)⟩
  obtain ⟨w,hw⟩ := rowsAt_boxDen (s := φ s) (by rw [← map_pow, hs])
    (independent_field_map φ ha) (φ.mem_fieldRange_self q) (φ.mem_fieldRange_self t)
    ho H i y
  obtain ⟨p,hp⟩ := paramEval_range φ T b w
  refine ⟨p,?_⟩
  rw [hp, hw, map_translateP, map_monicP, paramDen_eval, mul_comm]
  rfl

theorem param_witness_basis (φ : K →+* F) (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (ho : tupleOmega (φ t) T b ∉ φ.fieldRange) (H : HasRows (φ q) (φ t) T b)
    (i : ColShape) :
    ∃ p : ParamRing K, rowsAt H (MvPolynomial.map φ (monicP ha i)) *
      paramEval φ T b (paramDen q t i) = paramEval φ T b p := by
  simpa only [translateP_zero] using param_witness φ hs ha ho H i 0

end
end BCMacdonald.Ward

/-! Specialization of a single normalized solution from independent
parameters to arbitrary tuples with Ω outside the ground field. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {K F E : Type*} [Field K] [Field F] [Field E] {q t s : K}
    {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

variable [CharZero K] [CharZero F] [CharZero E]

theorem paramSpec_rows (φ : K →+* F) (ψ : K →+* E)
    (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hj : Function.Injective (paramEval φ T b))
    (ho : tupleOmega (ψ t) U c ∉ ψ.fieldRange)
    (H : HasRows (φ q) (φ t) T b) (H' : HasRows (ψ q) (ψ t) U c)
    (g : MvPolynomial ℕ K) :
    SpecAt (paramEval φ T b) (paramEval ψ U c)
      (rowsAt H (MvPolynomial.map φ g)) (rowsAt H' (MvPolynomial.map ψ g)) := by
  let j := paramEval φ T b
  let v := paramEval ψ U c
  have ht : t ≠ 0 := ha.ne_zero 1
  have hq : q ≠ 0 := ha.ne_zero 0
  have hgen := paramOmega_outside φ ht hj
  choose p hp using param_witness_basis φ hs ha hgen H
  let a := fun i => v (p i) / v (paramDen q t i)
  let M := (monicP (independent_field_map ψ ha)).constr E a
  have hb (i : ColShape) : SpecAt j v
      (rowsAt H (MvPolynomial.map φ (monicP ha i))) (M (MvPolynomial.map ψ (monicP ha i))) := by
    refine ⟨p i,paramDen q t i,paramDen_ne ψ hq ht ho i,hp i,?_⟩
    rw [map_monicP ψ ha]
    unfold M
    rw [Module.Basis.constr_basis]
    exact div_mul_cancel₀ _ (paramDen_ne ψ hq ht ho i)
  have hc (z : K) : SpecAt j v (φ z) (ψ z) := by
    simpa only [j,v,paramEval_C] using specAt_map j v (C z)
  have hw := specAt_ground φ ψ j v hc (monicP ha) (L := rowsAt H) (M := M) hb
  have he := paramSpec_identify φ ψ ha hj ho H H' hw
  rw [← he]
  exact hw g

theorem paramSpec_clear (φ : K →+* F) (ψ : K →+* E)
    (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hj : Function.Injective (paramEval φ T b))
    (ho : tupleOmega (ψ t) U c ∉ ψ.fieldRange)
    (H : HasRows (φ q) (φ t) T b) (H' : HasRows (ψ q) (ψ t) U c)
    (g : MvPolynomial ℕ K) {p d : ParamRing K}
    (hw : rowsAt H (MvPolynomial.map φ g) * paramEval φ T b d = paramEval φ T b p) :
    rowsAt H' (MvPolynomial.map ψ g) * paramEval ψ U c d = paramEval ψ U c p :=
  (paramSpec_rows φ ψ hs ha hj ho H H' g).clear hj hw

end
end BCMacdonald.Ward

/-! The box-cleared numerator can be chosen once for every target
parameter tuple. In particular the two restriction identities and the
diagonal use one polynomial, even though their parameter maps have kernels. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

universe u
variable {K : Type u} [Field K] [CharZero K] {q t s : K}

def UniformNum (q t : K) (f : MvPolynomial ℕ K) (p d : ParamRing K) : Prop :=
  ∀ {E : Type u} [Field E] [CharZero E] (ψ : K →+* E) (U : E) (c : Fin 4 → E),
    tupleOmega (ψ t) U c ∉ ψ.fieldRange → ∀ H : HasRows (ψ q) (ψ t) U c,
      rowsAt H (MvPolynomial.map ψ f) * paramEval ψ U c d = paramEval ψ U c p

theorem uniform_of_generic {F : Type*} [Field F] [CharZero F]
    (φ : K →+* F) (T : F) (b : Fin 4 → F) (hj : Function.Injective (paramEval φ T b))
    (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t]) (i : ColShape) (x : ℕ → K) :
    ∃ p, UniformNum q t (translateP x (monicP ha i)) p (paramDen q t i) := by
  have ho := paramOmega_outside φ (show t ≠ 0 from ha.ne_zero 1) hj
  have H := lifted_rows φ hs ha ho
  obtain ⟨p,hp⟩ := param_witness φ hs ha ho H i x
  refine ⟨p,?_⟩
  intro E _ _ ψ U c hu H'
  exact paramSpec_clear φ ψ hs ha hj hu H H' _ hp

theorem uniform_numerator (hs : s^2 = q) (ha : AlgebraicIndependent ℚ ![q,t])
    (i : ColShape) (x : ℕ → K) :
    ∃ p, UniformNum q t (translateP x (monicP ha i)) p (paramDen q t i) := by
  let R := ParamRing K
  let j := algebraMap R (FractionRing R)
  have hj : Function.Injective j := IsFractionRing.injective R (FractionRing R)
  exact uniform_of_generic (j.comp C) (j (X 0)) (fun l : Fin 4 => j (X l.succ))
    (by rw [paramEval_generic]; exact hj) hs ha i x

end
end BCMacdonald.Ward

/-! A common polynomial identity gives functoriality without first
constructing a pullback of a linear form along a field embedding. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

universe u
variable {K F E : Type u} [Field K] [Field F] [Field E]
    {φ : K →+* F} {ψ : K →+* E} {T : F} {b : Fin 4 → F} {U : E} {c : Fin 4 → E}

theorem paramEval_map (θ : F →+* E) (hk : ∀ a, θ (φ a) = ψ a)
    (ht : θ T = U) (hb : ∀ i, θ (b i) = c i) (p : ParamRing K) :
    θ (paramEval φ T b p) = paramEval ψ U c p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [paramEval_C,paramEval_C,hk]
  | add p r hp hr => rw [map_add,map_add,map_add,hp,hr]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,paramEval_X,paramEval_X]
    fin_cases i <;> simp [ht,hb]

variable [CharZero F] [CharZero E] {q t : K}

theorem UniformNum.map {f : MvPolynomial ℕ K} {p : ParamRing K} {i : ColShape}
    (hw : UniformNum q t f p (paramDen q t i)) (hq : q ≠ 0) (ht : t ≠ 0)
    (θ : F →+* E) (hk : ∀ a, θ (φ a) = ψ a)
    (hT : θ T = U) (hb : ∀ i, θ (b i) = c i)
    (ho : tupleOmega (φ t) T b ∉ φ.fieldRange)
    (ho' : tupleOmega (ψ t) U c ∉ ψ.fieldRange)
    (H : HasRows (φ q) (φ t) T b) (H' : HasRows (ψ q) (ψ t) U c) :
    θ (rowsAt H (MvPolynomial.map φ f)) = rowsAt H' (MvPolynomial.map ψ f) := by
  have he := congrArg θ (hw φ T b ho H)
  rw [map_mul,paramEval_map θ hk hT hb,paramEval_map θ hk hT hb] at he
  exact mul_right_cancel₀ (paramDen_ne ψ hq ht ho' i) (he.trans (hw ψ U c ho' H').symm)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset Pole Grid
noncomputable section

variable {F : Type*} [Field F]

def lineLetters (b : Fin 4 → F) (z : F) (i : Fin 4) := if i = 3 then b i * z else b i

theorem lineRank_fixed_off (t T : F) (b : Fin 4 → F) (z : F)
    {S : Finset (Fin 4)} (h3 : 3 ∉ S) :
    flipRank t T (lineLetters b z) S = flipRank t T b S := by
  have hp : (∏ i ∈ S, lineLetters b z i) = ∏ i ∈ S, b i := by
    refine prod_congr rfl fun i hi => ?_
    simp [lineLetters, ne_of_mem_of_not_mem hi h3]
  simp only [flipRank, hp]

theorem lineRank_fixed_on (t T : F) (b : Fin 4 → F) (z : F)
    {S : Finset (Fin 4)} (h3 : 3 ∈ S) (hz : z ≠ 0) :
    flipRank t (T*z) (lineLetters b z⁻¹) S = flipRank t T b S := by
  have hp : (∏ i ∈ S, lineLetters b z⁻¹ i) = (∏ i ∈ S, b i) * z⁻¹ := by
    calc
      _ = ∏ i ∈ S, b i * (if i = 3 then z⁻¹ else 1) := by
        refine prod_congr rfl fun i hi => ?_
        by_cases h : i = 3 <;> simp [lineLetters, h]
      _ = (∏ i ∈ S, b i) * (∏ i ∈ S, if i = 3 then z⁻¹ else 1) := prod_mul_distrib
      _ = (∏ i ∈ S, b i) * z⁻¹ := by
        congr 1
        exact prod_eq_single_of_mem 3 h3 (by intro i hi hne; simp [hne])
  rw [flipRank, flipRank, hp]
  field_simp [hz]

theorem lineOmega (t T : F) (b : Fin 4 → F) (x y : F) :
    tupleOmega t (T*x) (lineLetters b y) = tupleOmega t T b * x^2 * y := by
  rw [tupleOmega_prod, tupleOmega_prod, Fin.prod_univ_four, Fin.prod_univ_four]
  simp [lineLetters]
  ring

theorem lineLetters_one (b : Fin 4 → F) : lineLetters b 1 = b := by
  funext i
  simp [lineLetters]

theorem lineLetters_regular {K : Type*} [Field K] (z : Pole.Frac K)
    (hz : Pole.Regular z 1) (b : Fin 4 → K) (i : Fin 4) :
    Pole.Regular (lineLetters (Grid.liftK ∘ b) z i) (b i) := by
  have hb : Pole.Regular (Grid.liftK (b i)) (b i) := mix_regular_base (b i)
  by_cases hi : i = 3
  · subst i
    simpa [lineLetters] using hb.mul hz
  · simpa [lineLetters, hi] using hb

end
end BCMacdonald.Ward
