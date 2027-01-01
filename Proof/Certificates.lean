import Proof.Evaluation

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- A certificate uses finitely many ordinary deleted-pair rows. -/
def RowCertificate (q t : F) (n e : ℕ) (f : MvPolynomial ℕ F) (c : F) : Prop :=
  ∃ l : List (ℕ × MvPolynomial ℕ F), f = C c +
    (l.map fun v => polynomialRow q t (t^n) (boundaryL q t e) (v.1+1) v.2).sum

theorem certificate_of_solution {q t : F} {n e : ℕ} {a : Fin 4 → F}
    (h : AlgebraicIndependent ℚ ![q,t]) (k : ℕ)
    (ho : tupleOmega t (t^n) a = q*t^k)
    (hb : fourNumerL (a 0) (a 1) (a 2) (a 3) = boundaryL q t e)
    {M : MvPolynomial ℕ F →ₗ[F] F} (hm : tupleSolution q t (t^n) a M)
    (f : MvPolynomial ℕ F) : RowCertificate q t n e f (M f) := by
  classical
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  have ht1 : t ≠ 1 := trans_ne_one (h.transcendental 1)
  have hd : ∀ i : ColShape, i ≠ 0 → boxEigen q t (tupleOmega t (t^n) a) i.row i.size ≠ 0 :=
    by rw [ho]; exact boxEigen_forward h k
  obtain ⟨h0,A,B⟩ := monicP_records h
  have hu := existsUnique_wardD hq ht ht1 (t^n) (a 0) (a 1) (a 2) (a 3) A B h0 hd
  obtain ⟨g,hg⟩ := normalized_preimage _ 1 M hm.1
    (annihilates_operator hq _ _ _ _ hm.2) hu f
  obtain ⟨l,hl⟩ := wardOperator_rows hq g
  rw [hb,hl,smul_eq_C_mul,mul_one] at hg
  exact ⟨l, by rw [hg,add_sub_cancel]⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward
noncomputable section

/-- The two polynomials have a common constant remainder modulo the
respective finite Ward tests. No specialization of an eigenbasis is needed. -/
theorem common_row_certificate (n b : ℕ) (hn : 0 < n) :
    ∃ c, RowCertificate q t n 0 (strictPoly b) c ∧ RowCertificate q t n 1 (weakPoly b) c := by
  obtain ⟨B,C,hB,hC,he⟩ := finite_exchange n
  refine ⟨B (strictPoly b),?_,?_⟩
  · apply certificate_of_solution ground_independent (2*n-1) _ _ hB
    · rw [tupleOmega_prod,boundaryB_prod,← pow_mul]
      have hpow : t^(n*2) = t^(2*n-1) * t := by
        rw [← pow_succ, show 2*n-1+1=n*2 by omega]
      rw [hpow]
      field_simp [parameters.t_ne]
    · exact fourNumerL_B t sqrtQ rfl
  · rw [he]
    apply certificate_of_solution ground_independent (2*n) _ _ hC
    · rw [tupleOmega_prod,boundaryC_prod,← pow_mul,Nat.mul_comm n]
      field_simp [parameters.t_ne]
    · exact fourNumerL_C sqrtT (sqrtQ*sqrtT) rfl (mul_pow _ _ 2)

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] (φ : F →+* E)

/-- Scalar projection along a field embedding. -/
theorem projection_exists :
    ∃ π : E →+ F, (∀ a, π (φ a) = a) ∧ (∀ b a, π (b*φ a) = π b*a) := by
  letI : Algebra F E := φ.toAlgebra
  let j := Algebra.linearMap F E
  have hj : Function.Injective j := φ.injective
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨p.toAddMonoidHom,fun a => DFunLike.congr_fun hp a,fun b a => ?_⟩
  change p (b*φ a) = p b*a
  rw [mul_comm, mul_comm (p b)]
  exact p.map_smul a b

def Projects (π : E →+ F) (p : MvPolynomial ℕ E) (g : MvPolynomial ℕ F) : Prop :=
  ∀ x, π (eval (φ ∘ x) p) = eval x g

theorem eval_ground (x : ℕ → F) (f : MvPolynomial ℕ F) :
    eval (φ ∘ x) (MvPolynomial.map φ f) = φ (eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, hf, map_X, eval_X, Function.comp_apply]

variable [CharZero F] [CharZero E] {q t : F}

theorem row_add_input (q t T : E) (a : AddMonoidAlgebra E ℤ) (r : ℕ)
    (f g : MvPolynomial ℕ E) :
    polynomialRow q t T a r (f+g) = polynomialRow q t T a r f + polynomialRow q t T a r g := by
  apply MvPolynomial.funext
  intro x
  simp only [map_add,eval_polynomialRow,wardRow,testNumerL,mul_add]

theorem row_scale_input (q t T : E) (a : AddMonoidAlgebra E ℤ) (r : ℕ)
    (c : E) (f : MvPolynomial ℕ E) :
    polynomialRow q t T a r (C c*f) = C c*polynomialRow q t T a r f := by
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_C, eval_polynomialRow, eval_polynomialRow, wardRow, wardRow,
    testNumerL, testNumerL, map_mul (liftDeleted _), liftDeleted, eval₂Hom_C, mul_left_comm _ (lc c), modeMap_lc_mul]

theorem project_row (π : E →+ F) (hπ : ∀ b a, π (b*φ a) = π b*a)
    (ht : t ≠ 0) (h1 : t ≠ 1) (T : F) (a : AddMonoidAlgebra F ℤ) (r : ℕ)
    (f : MvPolynomial ℕ E) : ∃ g : MvPolynomial ℕ F, Projects φ π
      (polynomialRow (φ q) (φ t) (φ T) (changeL φ a) r f)
      (polynomialRow q t T a r g) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    refine ⟨u+v,fun x => ?_⟩
    rw [row_add_input,row_add_input,map_add,map_add,map_add,hu x,hv x]
  | monomial d c =>
    let m := monomial d (1:F)
    have he : monomial d c = C c * MvPolynomial.map φ m := by
      simp [m, C_mul_monomial]
    refine ⟨C (π c)*m,fun x => ?_⟩
    rw [he,row_scale_input,row_scale_input,← map_polynomialRow φ ht h1,
      map_mul (eval (φ ∘ x)),map_mul (eval x),eval_C,eval_C,eval_ground,hπ]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
    (φ : F →+* E) {q t : F}

theorem project_certificate_terms (π : E →+ F) (hπ : ∀ b a, π (b*φ a) = π b*a)
    (ht : t ≠ 0) (h1 : t ≠ 1) (T : F) (a : AddMonoidAlgebra F ℤ)
    (l : List (ℕ × MvPolynomial ℕ E)) :
    ∃ k : List (ℕ × MvPolynomial ℕ F), Projects φ π
      (l.map fun v => polynomialRow (φ q) (φ t) (φ T) (changeL φ a) (v.1+1) v.2).sum
      (k.map fun v => polynomialRow q t T a (v.1+1) v.2).sum := by
  induction l with
  | nil => exact ⟨[], fun x => by simp⟩
  | cons v l ih =>
    obtain ⟨g,hg⟩ := project_row φ (q := q) π hπ ht h1 T a (v.1+1) v.2
    obtain ⟨k,hk⟩ := ih
    refine ⟨(v.1,g)::k,fun x => ?_⟩
    simp only [List.map_cons,List.sum_cons,map_add,hg x,hk x]

theorem RowCertificate.project (π : E →+ F) (hi : ∀ a, π (φ a) = a)
    (hπ : ∀ b a, π (b*φ a) = π b*a) (ht : t ≠ 0) (h1 : t ≠ 1)
    {n e : ℕ} {f : MvPolynomial ℕ F} {c : E}
    (h : RowCertificate (φ q) (φ t) n e (MvPolynomial.map φ f) c) :
    RowCertificate q t n e f (π c) := by
  obtain ⟨l,hl⟩ := h
  have he : boundaryL (φ q) (φ t) e = changeL φ (boundaryL q t e) := by
    unfold boundaryL
    split <;> simp only [map_mul,map_one,map_sub,map_add,map_pow,changeL_lc,changeL_lp]
  rw [← map_pow,he] at hl
  obtain ⟨k,hk⟩ := project_certificate_terms φ (q := q) π hπ ht h1 (t^n) (boundaryL q t e) l
  refine ⟨k,?_⟩
  apply MvPolynomial.funext
  intro x
  have H := congrArg (fun p => π (eval (φ ∘ x) p)) hl
  dsimp only at H
  rw [eval_ground,hi,map_add,map_add,eval_C,hk x] at H
  rw [H,map_add,eval_C]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal Quadratic MvPolynomial
noncomputable section

namespace LevelScalars
variable {n m e : ℕ} {F : Type*} [Field F] [CharZero F] (A : LevelScalars n F)

def evalPowers (f : MvPolynomial ℕ F) : K n :=
  eval (fun j => ps (coords n) (j+1)) (MvPolynomial.map A.torusMap f)

omit [CharZero F] in
theorem power_level_ne_one (hm : 0 < m) : A.q ^ m ≠ 1 := by
  intro he
  have H := congrArg A.torusMap he
  rw [map_pow, A.q_eq, map_one] at H
  exact q_units n m hm (sub_eq_zero.mpr H.symm)

theorem sample_row (hm : 0 < m) (hq : A.q ≠ 0) (e r : ℕ) (g : MvPolynomial ℕ F) :
    A.evalPowers (polynomialRow A.q (A.q^m) ((A.q^m)^n) (boundaryL A.q (A.q^m) e) r g) =
      wardRow (ps (coords n)) (Q n) (Q n ^ m) ((Q n ^ m)^n)
        (boundaryL (Q n) (Q n ^ m) e) r (MvPolynomial.map A.torusMap g) := by
  letI : CharZero (K n) := char_zero n
  have ht := pow_ne_zero m hq
  have h1 := A.power_level_ne_one hm
  rw [evalPowers,map_polynomialRow A.torusMap ht h1]
  have ht' : A.torusMap (A.q^m) ≠ 0 := (map_ne_zero_iff _ A.torusMap.injective).mpr ht
  have h1' : A.torusMap (A.q^m) ≠ 1 :=
    fun h => h1 (A.torusMap.injective (h.trans (map_one _).symm))
  rw [wardRow_input ht' h1']
  unfold boundaryL
  split <;> simp only [map_mul,map_one,map_sub,map_add,map_pow,changeL_lc,changeL_lp,A.q_eq]

theorem certificate_CT (hn : 0 < n) (hm : 0 < m) (he : e = 0 ∨ e = 1) (hq : A.q ≠ 0)
    {f : MvPolynomial ℕ F} {c : F}
    (h : RowCertificate A.q (A.q^m) n e f c) :
    ClearedCT (embed (base n (1+e) m) * A.evalPowers f)
      (levelMass n m e * A.seriesMap c) := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero,evalPowers,MvPolynomial.map_C,eval_C]
    rw [mul_comm, mul_comm (levelMass _ _ _)]
    exact (tracks_base n (1+e) m).cleared.mul_scalar (A.matched c)
  | cons v l ih =>
    rw [List.map_cons,List.sum_cons,add_left_comm]
    have ha (p g : MvPolynomial ℕ F) :
        A.evalPowers (p+g) = A.evalPowers p + A.evalPowers g := by simp [evalPowers]
    rw [ha,mul_add,A.sample_row hm hq]
    simpa only [zero_add] using (A.wardRow_zero hn hm he (v.1+1) v.2).add ih

/-- A common certificate over any larger field suffices. The two
projections use the same scalar retraction. -/
theorem certificate_pair_CT {E : Type*} [Field E] [CharZero E] (φ : F →+* E)
    (hn : 0 < n) (hm : 0 < m) (hq : A.q ≠ 0) {f g : MvPolynomial ℕ F}
    {c : E} (hB : RowCertificate (φ A.q) (φ (A.q^m)) n 0 (MvPolynomial.map φ f) c)
    (hC : RowCertificate (φ A.q) (φ (A.q^m)) n 1 (MvPolynomial.map φ g) c) :
    ∃ z, ClearedCT (embed (base n 1 m) * A.evalPowers f) (levelMass n m 0 * z) ∧
      ClearedCT (embed (base n 2 m) * A.evalPowers g) (levelMass n m 1 * z) := by
  obtain ⟨π,hi,hπ⟩ := projection_exists φ
  have ht := pow_ne_zero m hq
  have h1 := A.power_level_ne_one hm
  exact ⟨A.seriesMap (π c),
    A.certificate_CT hn hm (Or.inl rfl) hq (hB.project φ π hi hπ ht h1),
    A.certificate_CT hn hm (Or.inr rfl) hq (hC.project φ π hi hπ ht h1)⟩

end LevelScalars

end
end BCMacdonald.Ward
