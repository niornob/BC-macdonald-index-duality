import Proof.SharpPoles

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

def translateP {F : Type*} [Field F] (x : ℕ → F) :
    MvPolynomial ℕ F →ₐ[F] MvPolynomial ℕ F :=
  aeval (fun k => X k + C (x k))

theorem eval_translateP {F : Type*} [Field F] (x y : ℕ → F) (p : MvPolynomial ℕ F) :
    eval y (translateP x p) = eval (y+x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [translateP]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [translateP]

theorem poly_translateP {F : Type*} [Field F] (p : MvPolynomial ℕ F)
    (L : MvPolynomial ℕ F →ₗ[F] F) :
    ∃ w : MvPolynomial ℕ F, ∀ x, L (translateP x p) = eval x w := by
  induction p using MvPolynomial.induction_on generalizing L with
  | C a =>
      refine ⟨C (L (C a)), fun x => ?_⟩
      simp [translateP]
  | add p q hp hq =>
      obtain ⟨w, hw⟩ := hp L
      obtain ⟨z, hz⟩ := hq L
      refine ⟨w+z, fun x => ?_⟩
      simp only [map_add, hw, hz]
  | mul_X p i ih =>
      let L' := L.comp (LinearMap.mulRight F (X i))
      obtain ⟨w, hw⟩ := ih L'
      obtain ⟨z, hz⟩ := ih L
      refine ⟨w + X i*z, fun x => ?_⟩
      have hform : translateP x (p*X i) = translateP x p * X i + C (x i) * translateP x p := by
        simp only [translateP, map_mul, aeval_X]
        ring
      rw [hform, L.map_add, ← MvPolynomial.smul_eq_C_mul, L.map_smul]
      have hw' : L (translateP x p * X i) = eval x w := by
        exact hw x
      rw [hw', hz x]
      simp

end
end BCMacdonald.Ward

/-! One-letter containment implies containment after every power-sum
translation. Use ordinary alphabets to separate each forbidden
coordinate as a polynomial in the translation variables. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [Preorder ι]
  {P : Module.Basis ι F (MvPolynomial ℕ F)} {wt : ι → ℕ}

theorem map_translateP {E : Type*} [Field E] (φ : E →+* F) (x : ℕ → E)
    (p : MvPolynomial ℕ E) :
    MvPolynomial.map φ (translateP x p) = translateP (φ ∘ x) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [translateP]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.map_X]
    simp [translateP]

variable [CharZero F]

theorem BranchAtOne.translate_letter (h : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (i : ι) (x : ℕ → F) (z : F) :
    ∃ (s : Finset ι) (c : ι → F), (∀ j ∈ s, j ≤ i) ∧
      translateP (x + Alphabet.letter z) (P i) = ∑ j ∈ s, c j • translateP x (P j) := by
  obtain ⟨s,c,hs,he⟩ := h i
  refine ⟨s,fun j => c j * z^(wt i-wt j),fun j hj => (hs j hj).1,?_⟩
  apply MvPolynomial.funext
  intro y
  rw [eval_translateP, ← add_assoc, ← eval_addLetterPoly, branch_polynomial hw i s c hs he]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    eval_C, eval_translateP]
  exact sum_congr rfl fun _ _ => by ring

theorem BranchAtOne.translate_ordinary (h : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (s : Finset F)
    (i j : ι) (hne : ¬ j ≤ i) :
    P.repr (translateP (ordinaryPowers s id) (P i)) j = 0 := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    have he : translateP (ordinaryPowers (∅ : Finset F) id) (P i) = P i := by
      apply MvPolynomial.funext
      intro x
      rw [eval_translateP, show ordinaryPowers (∅ : Finset F) id = 0 by
        funext k; simp [ordinaryPowers], add_zero]
    rw [he, P.repr_self, Finsupp.single_eq_of_ne (show j ≠ i from fun hij => hne (le_of_eq hij))]
  | @insert z s hz ih =>
    have he : ordinaryPowers (insert z s) id = ordinaryPowers s id + Alphabet.letter z := by
      funext k
      simp only [ordinaryPowers, sum_insert hz, id_eq, Pi.add_apply, Alphabet.letter, add_comm]
    obtain ⟨r,c,hr,hc⟩ := h.translate_letter hw i (ordinaryPowers s id) z
    rw [he, hc, map_sum, Finsupp.finset_sum_apply]
    refine sum_eq_zero fun k hk => ?_
    rw [map_smul, Finsupp.smul_apply, ih k (fun hle => hne (hle.trans (hr _ hk))), smul_zero]

theorem BranchAtOne.translate_support (h : BranchAtOne P wt)
    (hw : ∀ i, HasWeight (P i) (wt i)) (x : ℕ → F) (i j : ι)
    (hj : j ∈ (P.repr (translateP x (P i))).support) : j ≤ i := by
  by_contra hne
  let L : MvPolynomial ℕ F →ₗ[F] F := (Finsupp.lapply j).comp P.repr.toLinearMap
  obtain ⟨w,hw'⟩ := poly_translateP (P i) L
  have he : w = 0 := by
    apply ordinary_ext 0
    intro s _ _
    rw [← hw', map_zero]
    exact h.translate_ordinary hw s i j hne
  apply Finsupp.mem_support_iff.mp hj
  change L (translateP x (P i)) = 0
  rw [hw', he, map_zero]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

theorem boxDen_support {F ι : Type*} [Field F] [Preorder ι]
    {D : Subring F} {P : Module.Basis ι F (MvPolynomial ℕ F)}
    {s : ι → Finset (ℕ × ℕ)} {q t Ω : F}
    (hΩ : Ω ∈ D) (hq : q ∈ D) (ht : t⁻¹ ∈ D) (hm : Monotone s)
    (L : MvPolynomial ℕ F →ₗ[F] F)
    (hr : ∀ j, boxDen q t Ω (s j) * L (P j) ∈ D) (i : ι)
    (p : MvPolynomial ℕ F) (hc : ∀ j, P.repr p j ∈ D)
    (hs : ∀ j ∈ (P.repr p).support, j ≤ i) :
    boxDen q t Ω (s i) * L p ∈ D := by
  classical
  have hp : p = ∑ j ∈ (P.repr p).support, (P.repr p j) • P j := by
    calc
      p = P.repr.symm (P.repr p) := by simp
      _ = Finsupp.linearCombination F P (P.repr p) := P.repr_symm_apply _
      _ = _ := by rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
  rw [hp, map_sum]
  simp only [L.map_smul, smul_eq_mul, mul_sum]
  apply D.sum_mem
  intro j hj
  have hsub : s j ⊆ s i := hm (hs j hj)
  have hmiss : (∏ x ∈ (s i \ s j), (1 - Ω * boxWeight q t x)) ∈ D := by
    apply D.prod_mem
    intro x hx
    exact D.sub_mem D.one_mem (D.mul_mem hΩ
      (D.mul_mem (D.pow_mem hq _) (D.pow_mem ht _)))
  have hfactor : boxDen q t Ω (s i) =
      boxDen q t Ω (s j) * ∏ x ∈ (s i \ s j), (1 - Ω * boxWeight q t x) := by
    simp only [boxDen]
    rw [mul_comm, Finset.prod_sdiff hsub]
  rw [hfactor]
  have he := D.mul_mem (D.mul_mem hmiss (hc j)) (hr j)
  convert he using 1
  ac_rfl

end
end BCMacdonald.Ward

/-! The denominator lemma for arbitrary ground-field power-sum
shifts, including the extra type B letter. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [DecidableEq F] [Preorder ι]
  {q t s : F} {P : Module.Basis ι F (MvPolynomial ℕ F)}
  {wt : ι → ℕ} {e : ι} {lam : ι → ℕ → ℕ} {cut : ι → ℕ}
  {K : Subfield F}

theorem existsUnique_rows_boxDen (hs : Transcendental ℚ s) (hsq : s^2 = q)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (hd : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ e → (0,0) ∈ diagramCells (lam i) (cut i))
    (hm : Monotone fun i => diagramCells (lam i) (cut i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (T a b c d : F) (hqK : q ∈ K) (htK : t ∈ K) (hΩ : boundaryOmega t T a b c d ∉ K)
    (B : Module.Basis ι K (MvPolynomial ℕ K)) (hP : ∀ i, MvPolynomial.map K.subtype (B i) = P i) :
    ∃! L : MvPolynomial ℕ F →ₗ[F] F, (L 1 = 1 ∧
      ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0) ∧
      ∀ (i : ι) (x : ℕ → K), ∃ w : MvPolynomial (Fin 5) K, aeval ![T,a,b,c,d] w =
        boxDen q t (boundaryOmega t T a b c d) (diagramCells (lam i) (cut i)) *
          L (translateP (K.subtype ∘ x) (P i)) := by
  obtain ⟨L,hL,hsharp⟩ := generic_rows_sharp hs hsq h hq1 ht1 H G h0 hw hd hne hm hc
    T a b c d hqK htK hΩ B hP
  refine ⟨L, ⟨hL, ?_⟩, ?_⟩
  · intro i x
    apply parameter_witness (K := K)
    intro D hk hT ha hb hC hD
    have ho := boundaryOmega_mem htK hk hT ha hb hC hD
    refine boxDen_support ho (hk _ hqK) (hk _ (K.inv_mem htK)) hm L
      (hsharp D hk hT ha hb hC hD) i _ ?_ (H.branch.translate_support H.homogeneous _ i)
    intro j
    rw [← hP i, ← map_translateP, repr_scalar_map K.subtype B P hP]
    exact hk _ (Subtype.property _)
  · intro M hM
    have he (i) (hi : i ≠ e) : (diagramCells (lam i) (cut i)).Nonempty := ⟨_, hne i hi⟩
    exact (existsUnique_generic_rows hs hsq h hq1 ht1 H G h0 hw he T a b c d hqK htK hΩ).unique
      hM.1 hL

end
end BCMacdonald.Ward

/-! Type A, §3. Read the finite first equation from the abstract
zero-mode eigenidentity, with zero padding to any admissible rank. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι I : Type*} [Field F] [CharZero F] {u v : F}

theorem first_of_vertex_zero [DecidableEq ι] (s : Finset ι) (a : ι → F) (hi : Set.InjOn a s)
    (ha : ∀ i ∈ s, a i ≠ 0) (hv : v ≠ 0) (h1 : v ≠ 1)
    {lam : ℕ → ℕ} {N : ℕ} (htail : ∀ j ≥ N, lam j = 0) (hn : N ≤ s.card)
    {f : MvPolynomial ℕ F} (h : vertexMode u v 0 f = vertexEigen u v lam N • f) :
    FirstDifferenceAt s a u v⁻¹ lam f := by
  have he := vertexMode_zero_finite s a hi ha u h1 f
  rw [h, smul_eq_C_mul, map_mul, eval_C, ← vertexEigen_stable u v lam htail hn,
    ← vertexEigen_scale u hv, add_mul, mul_assoc (1-v), mul_assoc (v^(s.card-1))] at he
  have hm := mul_left_cancel₀ (sub_ne_zero.mpr h1.symm) (add_left_cancel he)
  unfold FirstDifferenceAt
  apply mul_left_cancel₀ (pow_ne_zero (s.card-1) hv)
  rw [hm, mul_sum]
  refine sum_congr rfl fun i hmem => ?_
  rw [firstWeight_rescale s a hv hmem, mul_assoc]

theorem vertexData_of_zero [Preorder I] [DecidableEq F] (hv : v ≠ 0) (h1 : v ≠ 1)
    {P : I → MvPolynomial ℕ F} {wt : I → ℕ} {lam : I → ℕ → ℕ} {cut : I → ℕ}
    (hw : ∀ i, HasWeight (P i) (wt i)) (hb : BranchAtOne P wt)
    (htail : ∀ i j, cut i ≤ j → lam i j = 0)
    (he : ∀ i, vertexMode u v 0 (P i) = vertexEigen u v (lam i) (cut i) • P i) :
    VertexData P wt lam cut u v :=
  ⟨hw,hb,htail,fun i s hn ha =>
    first_of_vertex_zero s id Function.injective_id.injOn ha hv h1 (htail i) hn (he i)⟩

end
end BCMacdonald.Ward

/-! A rational-linear extension of Laurent constant coefficient.
Only its restriction to Laurent monomials is specified or used. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F] {q t : F}

theorem boxMon_coeff (h : AlgebraicIndependent ℚ ![q,t]) (p : ℤ × ℤ) :
    ∃ L : F →ₗ[ℚ] ℚ, ∀ r, L (boxMon q t r) = if r = p then 1 else 0 := by
  let f := Finsupp.linearCombination ℚ (boxMon q t)
  have hi : Function.Injective f := boxMon_independent h
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(Finsupp.lapply p).comp g, fun r => ?_⟩
  have he := DFunLike.congr_fun hg (Finsupp.single r 1)
  have he' : g (boxMon q t r) = Finsupp.single r 1 := by
    simpa [f] using he
  change g (boxMon q t r) p = _
  rw [he', Finsupp.single_apply]

theorem boxMon_pairing (h : AlgebraicIndependent ℚ ![q,t]) :
    ∃ L : F →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ p r, L (boxMon q t p * (boxMon q t r)⁻¹) =
      if p = r then 1 else 0 := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  obtain ⟨L,hL⟩ := boxMon_coeff h 0
  refine ⟨L, by simpa [boxMon] using hL 0, fun p r => ?_⟩
  have he : boxMon q t p * (boxMon q t r)⁻¹ = boxMon q t (p-r) := by
    simp only [boxMon, Prod.fst_sub, Prod.snd_sub, zpow_sub₀ hq, zpow_sub₀ ht, div_eq_mul_inv,
      mul_inv_rev]
    ac_rfl
  simp only [he, hL, sub_eq_zero]

end
end BCMacdonald.Ward

/-! Type A, equation (10). The product of spectral differences
determines containment after a drop by one in weight. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F] {q t : F}

def boxChi (q t : F) (s : Finset (ℕ × ℕ)) := ∑ x ∈ s, boxMon q t (boxPlus x)

def boxChiBar (q t : F) (s : Finset (ℕ × ℕ)) := ∑ x ∈ s, (boxMon q t (boxPlus x))⁻¹

theorem boxChi_inter (h : AlgebraicIndependent ℚ ![q,t]) :
    ∃ L : F →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ s r, L (boxChi q t s * boxChiBar q t r) =
      ((s ∩ r).card : ℚ) := by
  obtain ⟨L, h1, hL⟩ := boxMon_pairing h
  refine ⟨L,h1,fun s r => ?_⟩
  rw [boxChi, boxChiBar, sum_mul, map_sum]
  have hi : s ∩ r = s.filter (· ∈ r) := by ext; simp
  rw [hi, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_sum, map_sum, hL, boxPlus_inj.eq_iff]
  simp

theorem boxChi_one_delete (h : AlgebraicIndependent ℚ ![q,t]) {s r : Finset (ℕ × ℕ)}
    (hw : r.card + 1 = s.card)
    (he : (boxChi q t r - boxChi q t s) * (boxChiBar q t r - boxChiBar q t s) = 1) :
    r ⊆ s := by
  obtain ⟨L,h1,hL⟩ := boxChi_inter h
  have hh := congrArg L he
  rw [sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hL, hL, hL, hL,
    inter_self, inter_self, inter_comm s r, h1] at hh
  have hw' : (r.card : ℚ) + 1 = s.card := by exact_mod_cast hw
  have hc : ((r ∩ s).card : ℚ) = r.card := by linarith
  have heq : r ∩ s = r :=
    eq_of_subset_of_card_le inter_subset_left (le_of_eq (by exact_mod_cast hc.symm))
  exact inter_eq_left.mp heq

end
end BCMacdonald.Ward

/-! The double commutator forces one-box support, before assuming
any branching. The identity of operators is still an input here. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I M : Type*} [Field F] [AddCommGroup M] [Module F M]

theorem coord_diagonal (P : Module.Basis I F M) (A : Module.End F M) (e : I → F)
    (he : ∀ i, A (P i) = e i • P i) (j : I) (f : M) :
    P.coord j (A f) = e j * P.coord j f := by
  classical
  have hh : (P.coord j).comp A = e j • P.coord j := by
    apply P.ext
    intro i
    change P.coord j (A (P i)) = e j • P.coord j (P i)
    rw [he, map_smul]
    by_cases h : i = j
    · rw [h]
    · simp [Module.Basis.coord_apply, P.repr_self, h]
  exact DFunLike.congr_fun hh f

def opBracket (A B : Module.End F M) := A.comp B - B.comp A

theorem coord_bracket (P : Module.Basis I F M) (A U : Module.End F M) (e : I → F)
    (he : ∀ i, A (P i) = e i • P i) (j i : I) :
    P.coord j (opBracket A U (P i)) = (e j - e i) * P.coord j (U (P i)) := by
  change P.coord j (A (U (P i)) - U (A (P i))) = _
  rw [map_sub, coord_diagonal P A e he, he, map_smul, map_smul, smul_eq_mul, sub_mul]

theorem coord_double_bracket (P : Module.Basis I F M) (A B U : Module.End F M) (e g : I → F)
    (he : ∀ i, A (P i) = e i • P i) (hg : ∀ i, B (P i) = g i • P i)
    (c : F) (h : ∀ f, opBracket B (opBracket A U) f = c • U f)
    (j i : I) (hj : P.coord j (U (P i)) ≠ 0) :
    (e j - e i) * (g j - g i) = c := by
  have hh := congrArg (P.coord j) (h (P i))
  rw [coord_bracket P B _ g hg, coord_bracket P A _ e he,
    map_smul, smul_eq_mul, ← mul_assoc, mul_comm (g j - g i)] at hh
  exact mul_right_cancel₀ hj hh

theorem pderiv_dilate (a : F) (f : MvPolynomial ℕ F) :
    pderiv 0 (dilate a f) = a • dilate a (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [dilate]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]
  | mul_X f i hf =>
    have he : dilate a (X i) = C (a^(i+1)) * X i := by simp [dilate]
    rw [map_mul, pderiv_mul, hf, pderiv_mul, map_add, map_mul, map_mul, he]
    cases i with
    | zero => simp [MvPolynomial.smul_eq_C_mul]; ring
    | succ i =>
      simp [pderiv_X_of_ne (Nat.succ_ne_zero i), MvPolynomial.smul_eq_C_mul,
        mul_assoc]

theorem deriv_coord_weight [Infinite F] {P : Module.Basis I F (MvPolynomial ℕ F)}
    {wt : I → ℕ} (hw : ∀ i, HasWeight (P i) (wt i)) {a : F}
    (ha : Function.Injective (fun n : ℕ => a^n))
    (i j : I) (hj : P.coord j (pderiv 0 (P i)) ≠ 0) : wt j + 1 = wt i := by
  have he := congrArg (P.coord j) (pderiv_dilate a (P i))
  have hd := coord_diagonal P (dilate a).toLinearMap (fun k => a^wt k)
    (fun k => (hw k).dilate_eq a) j (pderiv 0 (P i))
  change P.coord j (dilate a (pderiv 0 (P i))) = _ at hd
  have hs : pderiv 0 (a^wt i • P i) = a^wt i • pderiv 0 (P i) :=
    (pderiv 0).toLinearMap.map_smul _ _
  rw [(hw i).dilate_eq, hs, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, hd, ← mul_assoc, ← pow_succ'] at he
  exact ha (mul_right_cancel₀ hj he.symm)

end
end BCMacdonald.Ward

/-! Spectral normalization for the two type A zero modes. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

theorem vertexEigen_cells (u v : F) (lam : ℕ → ℕ) (n : ℕ) :
    vertexEigen u v lam n = 1 + (1-v)*(u-1) *
      ∑ x ∈ diagramCells lam n, u^x.2*v^x.1 := by
  rw [vertexEigen, diagram_sum, mul_assoc (1-v)]
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_mul]
  rw [← geom_sum_mul u (lam i)]
  ring

theorem vertexEigen_chi (q t : F) (lam : ℕ → ℕ) (n : ℕ) :
    vertexEigen q⁻¹ t lam n = 1 + (1-t)*(q⁻¹-1) * boxChi q t (diagramCells lam n) := by
  rw [vertexEigen_cells]
  simp [boxChi, boxMon, boxPlus]

theorem vertexEigen_chiBar (q t : F) (lam : ℕ → ℕ) (n : ℕ) :
    vertexEigen q t⁻¹ lam n = 1 + (1-t⁻¹)*(q-1) * boxChiBar q t (diagramCells lam n) := by
  rw [vertexEigen_cells]
  simp [boxChiBar, boxMon_plus]

end
end BCMacdonald.Ward

/-! Type A §5. No assumption of branching or of either VertexData
record is used to get derivative containment. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F] [CharZero F] [Preorder I] {q t : F}
  {P : Module.Basis I F (MvPolynomial ℕ F)} {wt : I → ℕ}
  {lam : I → ℕ → ℕ} {cut : I → ℕ}

theorem derivative_of_double_bracket (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) (hw : ∀ i, HasWeight (P i) (wt i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (hs : ∀ i j, diagramCells (lam j) (cut j) ⊆ diagramCells (lam i) (cut i) → j ≤ i)
    (hA : ∀ i, vertexMode q⁻¹ t 0 (P i) = vertexEigen q⁻¹ t (lam i) (cut i) • P i)
    (hB : ∀ i, vertexMode q t⁻¹ 0 (P i) = vertexEigen q t⁻¹ (lam i) (cut i) • P i)
    (hcomm : ∀ f, opBracket (vertexLinear q t⁻¹ 0)
      (opBracket (vertexLinear q⁻¹ t 0) (pderiv 0).toLinearMap) f =
        ((1-t)*(q⁻¹-1)*((1-t⁻¹)*(q-1))) • pderiv 0 f)
    (i : I) : pderiv 0 (P i) ∈ boxSlice F P wt i 1 := by
  have ha : Function.Injective (fun n : ℕ => q^n) := by
    intro m n he
    have hh : boxMon q t (m,0) = boxMon q t (n,0) := by simp [boxMon, he]
    have hm := congrArg Prod.fst ((boxMon_independent h).injective hh)
    change (m : ℤ) = (n : ℤ) at hm
    exact_mod_cast hm
  have hn : (1-t)*(q⁻¹-1)*((1-t⁻¹)*(q-1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht1.symm)
      (sub_ne_zero.mpr (by simpa using hq1)))
      (mul_ne_zero (sub_ne_zero.mpr (by simpa using ht1)) (sub_ne_zero.mpr hq1))
  apply (P.mem_span_image).mpr
  intro j hj
  have hj' : P.coord j (pderiv 0 (P i)) ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hd := deriv_coord_weight hw ha i j hj'
  refine ⟨hs i j (boxChi_one_delete h (by rw [hc, hc, hd]) ?_),hd⟩
  have he := coord_double_bracket P (vertexLinear q⁻¹ t 0) (vertexLinear q t⁻¹ 0)
    (pderiv 0).toLinearMap (fun k => vertexEigen q⁻¹ t (lam k) (cut k))
    (fun k => vertexEigen q t⁻¹ (lam k) (cut k)) hA hB _ hcomm j i hj'
  simp only [vertexEigen_chi, vertexEigen_chiBar] at he
  apply mul_left_cancel₀ hn
  linear_combination he

theorem vertex_modes_of_bracket (h : AlgebraicIndependent ℚ ![q,t])
    (hq1 : q ≠ 1) (ht1 : t ≠ 1) (hw : ∀ i, HasWeight (P i) (wt i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (hs : ∀ i j, diagramCells (lam j) (cut j) ⊆ diagramCells (lam i) (cut i) → j ≤ i)
    (hA : ∀ i, vertexMode q⁻¹ t 0 (P i) = vertexEigen q⁻¹ t (lam i) (cut i) • P i)
    (hB : ∀ i, vertexMode q t⁻¹ 0 (P i) = vertexEigen q t⁻¹ (lam i) (cut i) • P i)
    (hcomm : ∀ f, opBracket (vertexLinear q t⁻¹ 0)
      (opBracket (vertexLinear q⁻¹ t 0) (pderiv 0).toLinearMap) f =
        ((1-t)*(q⁻¹-1)*((1-t⁻¹)*(q-1))) • pderiv 0 f)
    (k : ℕ) :
    Deletes P wt k (vertexLinear q⁻¹ t k) ∧ Deletes P wt k (vertexLinear q t⁻¹ k) := by
  have hd := derivative_of_double_bracket h hq1 ht1 hw hc hs hA hB hcomm
  exact ⟨vertex_deletes P wt _ _ ht1 _ hA hd k,
    vertex_deletes P wt _ _ (by simpa using ht1) _ hB hd k⟩

end
end BCMacdonald.Ward

/-! Spectral separation across all degrees, without a common
padding assumption. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ F] {q t : F}

theorem boxChi_injective (h : AlgebraicIndependent ℚ ![q,t]) :
    Function.Injective (boxChi q t) := by
  intro s r he
  ext x
  obtain ⟨L,hL⟩ := boxMon_coeff h (boxPlus x)
  have hc := congrArg L he
  simp only [boxChi, map_sum, hL, boxPlus_inj.eq_iff] at hc
  by_cases hs : x ∈ s <;> by_cases hr : x ∈ r <;> simp_all

theorem vertexEigen_separates (h : AlgebraicIndependent ℚ ![q,t]) (hq : q ≠ 1) (ht : t ≠ 1)
    {lam mu : ℕ → ℕ} {n m : ℕ}
    (he : vertexEigen q⁻¹ t lam n = vertexEigen q⁻¹ t mu m) :
    diagramCells lam n = diagramCells mu m := by
  have hn : (1-t)*(q⁻¹-1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr (by simpa using hq))
  rw [vertexEigen_chi, vertexEigen_chi] at he
  exact boxChi_injective h (mul_left_cancel₀ hn (add_left_cancel he))

end
end BCMacdonald.Ward
