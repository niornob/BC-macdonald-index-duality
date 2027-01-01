import Mathlib.Algebra.MvPolynomial.Eval
import Proof.GenericRows
import Proof.Regularity

namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F]

def localPoint (D : Subring F) (p : F) (hp : p ∈ D) : Subring F where
  carrier := {x | ∃ u ∈ D, x * (1+p*u) ∈ D}
  zero_mem' := by
    refine ⟨0, D.zero_mem, ?_⟩
    simp
  one_mem' := by
    refine ⟨0, D.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨u,hu,hxu⟩ := hx
    obtain ⟨v,hv,hyv⟩ := hy
    refine ⟨u+v+p*u*v, D.add_mem (D.add_mem hu hv) (D.mul_mem (D.mul_mem hp hu) hv), ?_⟩
    have hpu : 1+p*u ∈ D := D.add_mem D.one_mem (D.mul_mem hp hu)
    have hpv : 1+p*v ∈ D := D.add_mem D.one_mem (D.mul_mem hp hv)
    have heq : 1+p*(u+v+p*u*v) = (1+p*u)*(1+p*v) := by ring
    rw [heq]
    have hdist : (x+y)*((1+p*u)*(1+p*v)) =
        x*(1+p*u)*(1+p*v)+y*(1+p*v)*(1+p*u) := by ring
    rw [hdist]
    have hleft : x*(1+p*u)*(1+p*v) ∈ D := D.mul_mem hxu hpv
    have hright : y*(1+p*v)*(1+p*u) ∈ D := D.mul_mem hyv hpu
    exact D.add_mem hleft hright
  mul_mem' := by
    intro x y hx hy
    obtain ⟨u,hu,hxu⟩ := hx
    obtain ⟨v,hv,hyv⟩ := hy
    refine ⟨u+v+p*u*v, D.add_mem (D.add_mem hu hv) (D.mul_mem (D.mul_mem hp hu) hv), ?_⟩
    have heq : 1+p*(u+v+p*u*v) = (1+p*u)*(1+p*v) := by ring
    rw [heq]
    have hmul : x*y*((1+p*u)*(1+p*v)) = (x*(1+p*u))*(y*(1+p*v)) := by ring
    rw [hmul]
    exact D.mul_mem hxu hyv
  neg_mem' := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := hx
    exact ⟨u,hu,by simpa only [neg_mul] using D.neg_mem hxu⟩

theorem localPoint_base {D : Subring F} {p x : F} (hp : p ∈ D) (hx : x ∈ D) :
    x ∈ localPoint D p hp := by
  refine ⟨0, D.zero_mem, ?_⟩
  simpa using hx

end
end BCMacdonald.Ward

/-! A point denominator equals one modulo p. This gives a direct
cancellation rule in any subring of the ambient field. -/
namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] {K : Subfield F} {D : Subring F} {p x Ω z w : F}

theorem localPoint_cancel (hp : p ∈ D) (hx : x ∈ localPoint D p hp)
    (hpx : x * p ∈ D) : x ∈ D := by
  obtain ⟨u,hu,he⟩ := hx
  have hm := D.sub_mem he (D.mul_mem hpx hu)
  rwa [mul_add,mul_one,← mul_assoc,add_sub_cancel_right] at hm

theorem localPoint_other (hz : z ∈ K) (hw : w ∈ K) (hk : ∀ a ∈ K, a ∈ D)
    (hp : z-Ω ∈ D) (hne : w ≠ z) :
    (w-Ω)⁻¹ ∈ localPoint D (z-Ω) hp := by
  have hu := hk _ (K.inv_mem (K.sub_mem hw hz))
  refine ⟨(w-z)⁻¹,hu,?_⟩
  have he : 1 + (z-Ω)*(w-z)⁻¹ = (w-Ω)*(w-z)⁻¹ := by
    conv_lhs => lhs; rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
    ring
  by_cases h : w = Ω
  · rw [h,sub_self,inv_zero,zero_mul]
    exact D.zero_mem
  · rw [he,← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr h),one_mul]
    exact hu

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

variable {F ι : Type*} [Field F]

private theorem listProd_mem (D : Subring F) (p : ι → F) (hp : ∀ i, p i ∈ D)
    (l : List ι) : (l.map p).prod ∈ D := by
  induction l with
  | nil => simp
  | cons i l ih => simp [D.mul_mem (hp i) ih]

def localList (D : Subring F) (p : ι → F) (hp : ∀ i, p i ∈ D) : Subring F where
  carrier := {x | ∃ l : List ι, x * (l.map p).prod ∈ D}
  zero_mem' := by
    refine ⟨[], ?_⟩
    simp
  one_mem' := by
    refine ⟨[], ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨l, hl⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨l ++ m, ?_⟩
    rw [List.map_append, List.prod_append]
    have hP : (l.map p).prod ∈ D := listProd_mem D p hp l
    have hQ : (m.map p).prod ∈ D := listProd_mem D p hp m
    convert D.add_mem (D.mul_mem hl hQ) (D.mul_mem hm hP) using 1
    · ring
  neg_mem' := by
    intro x hx
    obtain ⟨l, hl⟩ := hx
    refine ⟨l, ?_⟩
    simpa [neg_mul] using D.neg_mem hl
  mul_mem' := by
    intro x y hx hy
    obtain ⟨l, hl⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨l ++ m, ?_⟩
    rw [List.map_append, List.prod_append]
    convert D.mul_mem hl hm using 1
    · ring

theorem localList_base {D : Subring F} {p : ι → F} (hp : ∀ i, p i ∈ D)
    {x : F} (hx : x ∈ D) : x ∈ localList D p hp := by
  exact ⟨[], by simpa using hx⟩

theorem localList_inv {D : Subring F} {p : ι → F} (hp : ∀ i, p i ∈ D)
    (i : ι) (hi : p i ≠ 0) : (p i)⁻¹ ∈ localList D p hp := by
  refine ⟨[i], ?_⟩
  simp [hi]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F ι : Type*} [Field F]

theorem corner_product {A : Subring F} (s : Finset ι) {p : ι → F}
    (hp : ∀ i, p i ∈ A) (i : ι) (x : F) (hm : p i * x ∈ A)
    (ho : i ∉ s → x ∈ A) : (∏ j ∈ s, p j) * x ∈ A := by
  classical
  by_cases hi : i ∈ s
  · have hrest : (∏ j ∈ s.erase i, p j) ∈ A := by
      apply A.prod_mem
      intro j hj
      exact hp j
    have hmem : (p i * x) * (∏ j ∈ s.erase i, p j) ∈ A := A.mul_mem hm hrest
    rw [← mul_prod_erase s p hi]
    convert hmem using 1
    ring
  · have hx : x ∈ A := ho hi
    have hprod : (∏ j ∈ s, p j) ∈ A := by
      apply A.prod_mem
      intro j hj
      exact hp j
    exact A.mul_mem hprod hx

end
end BCMacdonald.Ward

/-! Clear the ordinary possible poles by intersecting with the local
bounds from deletion. There is no assumption of unique factorization,
and a clearing list can contain a given centre arbitrarily often. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F ι : Type*} [Field F] {D : Subring F} {p : ι → F} {x : F}

theorem clear_list (hp : ∀ i, p i ∈ D) (hx : x ∈ localList D p hp)
    (hl : ∀ i, x ∈ localPoint D (p i) (hp i)) : x ∈ D := by
  obtain ⟨l,h⟩ := hx
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have hprod : (l.map p).prod ∈ D := by
      clear h ih
      induction l with
      | nil => simp
      | cons j l hh => rw [List.map_cons,List.prod_cons]; exact D.mul_mem (hp j) hh
    apply ih
    refine localPoint_cancel (hp i)
      ((localPoint D (p i) (hp i)).mul_mem (hl i) (localPoint_base _ hprod)) ?_
    rw [List.map_cons,List.prod_cons,mul_left_comm] at h
    rwa [mul_comm _ (p i)]

theorem clear_corners (hp : ∀ i, p i ∈ D) (s : Finset ι)
    (hx : x ∈ localList D p hp)
    (hl : ∀ i, p i * x ∈ localPoint D (p i) (hp i) ∧
      (i ∉ s → x ∈ localPoint D (p i) (hp i))) :
    (∏ i ∈ s, p i) * x ∈ D := by
  refine clear_list hp ((localList D p hp).mul_mem
    (localList_base hp (D.prod_mem fun i _ => hp i)) hx) ?_
  intro i
  exact corner_product s (fun j => localPoint_base (hp i) (hp j)) i x (hl i).1 (hl i).2

end
end BCMacdonald.Ward

/-! Denominator factors of the moments note. Row and column indices
start at zero. The two forms differ by a unit in the scalar field. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {K : Subfield F} {D : Subring F} {q t Ω : F}

def boxCentre (q t : F) (ij : ℕ × ℕ) := (q^ij.2)⁻¹ * t^ij.1

def boxFactorAt (q t Ω : F) (ij : ℕ × ℕ) := boxCentre q t ij - Ω

def boxWeight (q t : F) (ij : ℕ × ℕ) := q^ij.2 * (t⁻¹)^ij.1

def boxDen (q t Ω : F) (s : Finset (ℕ × ℕ)) := ∏ ij ∈ s, (1-Ω*boxWeight q t ij)

theorem boxCentre_mem (hqK : q ∈ K) (htK : t ∈ K) (ij : ℕ × ℕ) :
    boxCentre q t ij ∈ K := K.mul_mem (K.inv_mem (K.pow_mem hqK _)) (K.pow_mem htK _)

theorem boxWeight_mem (hqK : q ∈ K) (htK : t ∈ K) (ij : ℕ × ℕ) :
    boxWeight q t ij ∈ K := K.mul_mem (K.pow_mem hqK _) (K.pow_mem (K.inv_mem htK) _)

theorem boxFactorAt_mem (hqK : q ∈ K) (htK : t ∈ K) (hk : ∀ a ∈ K, a ∈ D)
    (hΩ : Ω ∈ D) (ij : ℕ × ℕ) : boxFactorAt q t Ω ij ∈ D :=
  D.sub_mem (hk _ (boxCentre_mem hqK htK ij)) hΩ

theorem boxFactorAt_ne (hqK : q ∈ K) (htK : t ∈ K) (hΩ : Ω ∉ K) (ij : ℕ × ℕ) :
    boxFactorAt q t Ω ij ≠ 0 := sub_ne_zero.mpr fun he =>
  hΩ (he ▸ boxCentre_mem hqK htK ij)

theorem boxFactorAt_scale (hq : q ≠ 0) (ht : t ≠ 0) (Ω : F) (ij : ℕ × ℕ) :
    1-Ω*boxWeight q t ij = boxWeight q t ij * boxFactorAt q t Ω ij := by
  have he : boxWeight q t ij * boxCentre q t ij = 1 := by
    rw [boxWeight,boxCentre,inv_pow,mul_mul_mul_comm,mul_inv_cancel₀ (pow_ne_zero _ hq),
      inv_mul_cancel₀ (pow_ne_zero _ ht),one_mul]
  rw [boxFactorAt,mul_sub,he,mul_comm Ω]

theorem boxDen_mem_of_clear (hq : q ≠ 0) (ht : t ≠ 0)
    (hqK : q ∈ K) (htK : t ∈ K) (hk : ∀ a ∈ K, a ∈ D)
    {s : Finset (ℕ × ℕ)} {x : F} (h : (∏ i ∈ s, boxFactorAt q t Ω i) * x ∈ D) :
    boxDen q t Ω s * x ∈ D := by
  simp only [boxDen, boxFactorAt_scale hq ht,prod_mul_distrib,mul_assoc]
  exact D.mul_mem (D.prod_mem fun i _ => hk _ (boxWeight_mem hqK htK i)) h

end
end BCMacdonald.Ward

/-! Intersect the ordinary Ward bound with the simple rectangle
bounds of the deleting recursion. The result is a single membership
in the original coefficient ring for the product over the diagram. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [Preorder ι]
  {q t Ω : F} {P : Module.Basis ι F (MvPolynomial ℕ F)}
  {U : MvPolynomial ℕ F →ₗ[F] MvPolynomial ℕ F} {wt : ι → ℕ} {e : ι}
  {lam : ι → ℕ → ℕ} {cut : ι → ℕ} {K : Subfield F} {D : Subring F}

theorem DeletingOperator.sharp_of_list
    (H : DeletingOperator P U wt (fun i => boxEigen q t Ω (lam i) (cut i)) e)
    (hd : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ e → (0,0) ∈ diagramCells (lam i) (cut i))
    (hm : Monotone fun i => diagramCells (lam i) (cut i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hqK : q ∈ K) (htK : t ∈ K) (hk : ∀ a ∈ K, a ∈ D) (hΩ : Ω ∈ D)
    (he : ∀ i, ∀ j ∈ H.rows.lower i, H.rows.entry i j ∈ D) (i : ι)
    (hx : H.functional (P i) ∈ localList D (boxFactorAt q t Ω) (boxFactorAt_mem hqK htK hk hΩ)) :
    boxDen q t Ω (diagramCells (lam i) (cut i)) * H.functional (P i) ∈ D := by
  have hp := boxFactorAt_mem hqK htK hk hΩ
  refine boxDen_mem_of_clear (h.ne_zero 0) (h.ne_zero 1) hqK htK hk (clear_corners hp _ hx ?_)
  rintro ⟨I,J⟩
  let A := localPoint D (boxFactorAt q t Ω (I,J)) (hp (I,J))
  have ha (x : F) (hx : x ∈ D) : x ∈ A := localPoint_base _ hx
  refine H.functional_box_bound hd hne hm hc h hq1 ht1 hqK htK I J A
    (fun x hx => ha x (hk x hx)) (ha _ hΩ) ?_ (fun u j hj => ha _ (he u j hj)) i
  exact fun x hx hne => localPoint_other (boxCentre_mem hqK htK (I,J)) hx hk (hp (I,J)) hne

omit [CharZero F] in
theorem CoeffOver.mono {n : ℕ} {A : Subring F} {p : MvPolynomial (Fin n) F}
    (h : CoeffOver D p) (hle : D ≤ A) : CoeffOver A p := fun i => hle (h i)

theorem ordinary_list_bound {n : ℕ} (hn : 0 < n) (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T a b c d : F) (L : MvPolynomial ℕ F →ₗ[F] F) (h1 : L 1 = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0)
    (hc : ∀ ks : List ℕ, 0 < ks.length → (∀ i ∈ ks, i < n) → ks.sum + ks.length ≤ n →
      CoeffOver D (pairProjection F n (genericRow q t T a b c d n ks)))
    (hqK : q ∈ K) (htK : t ∈ K) (hΩ : boundaryOmega t T a b c d ∉ K)
    (hk : ∀ x ∈ K, x ∈ D) (ho : boundaryOmega t T a b c d ∈ D)
    (htk : ∀ k : ℕ, 0 < k → t^k ≠ 1)
    {p : MvPolynomial ℕ F} (hp : RowBound p n)
    (ha : CoeffOver D (pairProjection F n p)) :
    L p ∈ localList D (boxFactorAt q t (boundaryOmega t T a b c d)) (boxFactorAt_mem hqK htK hk ho) := by
  have hf := boxFactorAt_mem hqK htK hk ho
  have hle : D ≤ localList D _ hf := fun _ h => localList_base hf h
  exact generic_rows_box_regular hn hq ht ht1 T a b c d _ L h1 hr
    (fun ks h1 h2 h3 => (hc ks h1 h2 h3).mono hle) hqK htK hΩ (fun x h => hle (hk x h))
    htk (fun I J _ _ => localList_inv hf (I,J) (boxFactorAt_ne hqK htK hΩ _)) hp (ha.mono hle)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

theorem pairGenerator_map {F G : Type*} [Field F] [Field G]
    (φ : F →+* G) (n k : ℕ) :
    MvPolynomial.map φ (pairGenerator F n k) = pairGenerator G n k := by
  classical
  unfold pairGenerator
  simp only [map_sum, map_add, map_mul, map_pow, map_C, map_X]
  refine sum_congr rfl fun i hi => ?_
  refine congrArg₂ (· + ·) ?_ rfl
  refine sum_congr rfl fun j hj => ?_
  rw [map_pair_cheb]

theorem map_pairProjection {F G : Type*} [Field F] [Field G]
    (φ : F →+* G) (n : ℕ) (f : MvPolynomial ℕ F) :
    MvPolynomial.map φ (pairProjection F n f) = pairProjection G n (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairProjection]
  | add p q hp hq =>
      have hp' : MvPolynomial.map φ (aeval (pairGenerator F n) p) =
          aeval (pairGenerator G n) (MvPolynomial.map φ p) := by simpa [pairProjection] using hp
      have hq' : MvPolynomial.map φ (aeval (pairGenerator F n) q) =
          aeval (pairGenerator G n) (MvPolynomial.map φ q) := by simpa [pairProjection] using hq
      simp only [pairProjection, map_add]
      rw [hp', hq']
  | mul_X p i hp =>
      have hp' : MvPolynomial.map φ (aeval (pairGenerator F n) p) =
          aeval (pairGenerator G n) (MvPolynomial.map φ p) := by simpa [pairProjection] using hp
      simp only [pairProjection, map_mul, aeval_X, MvPolynomial.map_X, pairGenerator_map]
      rw [hp']

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

theorem repr_scalar_map {F E I : Type*} [Field F] [Field E]
    (φ : E →+* F) (B : Module.Basis I E (MvPolynomial ℕ E))
    (P : Module.Basis I F (MvPolynomial ℕ F))
    (hP : ∀ i, MvPolynomial.map φ (B i) = P i)
    (f : MvPolynomial ℕ E) (j : I) :
    P.repr (MvPolynomial.map φ f) j = φ (B.repr f j) := by
  classical
  let c := B.repr f
  have hmap (i : I) (a : E) :
      MvPolynomial.map φ (a • B i) = φ a • P i := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.map_C, hP]
  have hrepr : MvPolynomial.map φ f = ∑ i ∈ c.support, φ (c i) • P i := by
    rw [show f = B.repr.symm c by simp [c], B.repr_symm_apply,
      Finsupp.linearCombination_apply]
    simp only [map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hmap i (c i)
  rw [hrepr]
  simp only [map_sum, map_smul, P.repr_self]
  simp [c, Finsupp.single_apply]
  intro hzero
  rw [hzero, map_zero]

end
end BCMacdonald.Ward

/-! The subring span of a scalar extension, with two ways of reading
off regular coefficients. Neither requires evaluation of fractions. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {E F ι : Type*} [Field E] [Field F] {φ : E →+* F} {D : Subring F}

inductive ScalarSpan (φ : E →+* F) (D : Subring F) : MvPolynomial ℕ F → Prop
  | lift (p : MvPolynomial ℕ E) : ScalarSpan φ D (MvPolynomial.map φ p)
  | add {p r} : ScalarSpan φ D p → ScalarSpan φ D r → ScalarSpan φ D (p + r)
  | scale (a : F) (ha : a ∈ D) {p} : ScalarSpan φ D p → ScalarSpan φ D (C a * p)

theorem ScalarSpan.step {p} (hp : ScalarSpan φ D p) (i : ℕ) :
    ScalarSpan φ D (p * X i) := by
  induction hp with
  | lift p =>
    have hh : ScalarSpan φ D (MvPolynomial.map φ (p * X i)) := .lift _
    rw [map_mul, MvPolynomial.map_X] at hh
    exact hh
  | add _ _ h g => rw [add_mul]; exact h.add g
  | scale a ha _ h => rw [mul_assoc]; exact .scale a ha h

theorem ScalarSpan.project (hφ : ∀ a, φ a ∈ D) {p} (hp : ScalarSpan φ D p) (n : ℕ) :
    CoeffOver D (pairProjection F n p) := by
  intro i
  induction hp with
  | lift p =>
    rw [← map_pairProjection, coeff_map]
    exact hφ _
  | add _ _ h g => rw [map_add, coeff_add]; exact D.add_mem h g
  | scale a ha _ h =>
    have he : pairProjection F n (C a) = C a := by simp [pairProjection]
    rw [map_mul, he, coeff_C_mul]
    exact D.mul_mem ha h

theorem ScalarSpan.coord (hφ : ∀ a, φ a ∈ D)
    (B : Module.Basis ι E (MvPolynomial ℕ E))
    (P : Module.Basis ι F (MvPolynomial ℕ F))
    (hP : ∀ i, MvPolynomial.map φ (B i) = P i) {p} (hp : ScalarSpan φ D p) (j : ι) :
    P.repr p j ∈ D := by
  induction hp with
  | lift p => rw [repr_scalar_map φ B P hP]; exact hφ _
  | add _ _ h g => rw [map_add, Finsupp.add_apply]; exact D.add_mem h g
  | scale a ha _ h =>
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact D.mul_mem ha h

theorem assign_row_parameters (φ : E →+* F) (v : Fin 5 → F) (hv : ∀ i, v i ∈ D)
    (w : MvPolynomial (ℕ ⊕ Fin 5) E) :
    ∃ p, ScalarSpan φ D p ∧ ∀ x, eval x p = eval (Sum.elim x v) (MvPolynomial.map φ w) := by
  induction w using MvPolynomial.induction_on with
  | C a => exact ⟨_, .lift (C a), fun x => by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp,ep⟩ := hf
    obtain ⟨r,hr,er⟩ := hg
    exact ⟨_, .add hp hr, fun x => by simp only [map_add, ep, er]⟩
  | mul_X f i hf =>
    obtain ⟨p,hp,ep⟩ := hf
    cases i with
    | inl i => exact ⟨_, hp.step i, fun x => by simp [ep]⟩
    | inr i => exact ⟨_, .scale _ (hv i) hp, fun x => by simp [ep, mul_comm]⟩

end
end BCMacdonald.Ward

/-! A single row polynomial over the q,t field before assigning
values to the rank and four boundary parameters. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]

def RowModel (q t : E) (r : ℕ) (f : MvPolynomial ℕ E)
    (w : MvPolynomial (ℕ ⊕ Fin 5) E) : Prop :=
  ∀ x, eval x w = wardRow (powerInput (x ∘ Sum.inl)) q t (x (.inr 0))
    (fourNumerL (x (.inr 1)) (x (.inr 2)) (x (.inr 3)) (x (.inr 4))) r f

omit [CharZero E] in
theorem rowModel_exists (q t : E) (r : ℕ) (f : MvPolynomial ℕ E) :
    ∃ w, RowModel q t r f w := by
  let p : ℕ → MvPolynomial (ℕ ⊕ Fin 5) E
    | 0 => 0
    | k+1 => X (.inl k)
  obtain ⟨w, hw⟩ := poly_wardRow p q t (X (.inr 0)) (X (.inr 1))
    (X (.inr 2)) (X (.inr 3)) (X (.inr 4)) r f
  refine ⟨w, fun x => ?_⟩
  have he : (fun j => eval x (p j)) = powerInput (x ∘ Sum.inl) := by
    funext j
    cases j <;> simp [p, powerInput]
  simp only [hw, he, eval_X]

theorem RowModel.map (φ : E →+* F) {q t : E} (ht : t ≠ 0) (h1 : t ≠ 1)
    {r : ℕ} {f : MvPolynomial ℕ E} {w : MvPolynomial (ℕ ⊕ Fin 5) E}
    (hw : RowModel q t r f w) :
    RowModel (φ q) (φ t) r (MvPolynomial.map φ f) (MvPolynomial.map φ w) := by
  obtain ⟨v,hv⟩ := rowModel_exists (φ q) (φ t) r (MvPolynomial.map φ f)
  suffices MvPolynomial.map φ w = v by rw [this]; exact hv
  apply MvPolynomial.funext_set (fun _ => Set.range φ)
    (fun _ => Set.infinite_range_of_injective φ.injective)
  intro x hx
  have he (k : ℕ ⊕ Fin 5) : ∃ a : E, φ a = x k := hx k (Set.mem_univ _)
  choose y hy using he
  have hy' : x = φ ∘ y := (_root_.funext hy).symm
  have hp : powerInput ((φ ∘ y) ∘ Sum.inl) = fun j => φ (powerInput (y ∘ Sum.inl) j) := by
    funext j
    cases j <;> simp [powerInput]
  have hm (g : MvPolynomial (ℕ ⊕ Fin 5) E) :
      eval (φ ∘ y) (MvPolynomial.map φ g) = φ (eval y g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, map_X, eval_X, Function.comp_apply]
  rw [hy', hm, hw y, hv (φ ∘ y), hp, map_wardRow φ ht h1]
  simp only [fourNumerL, map_mul, map_one, map_sub, changeL_lc, changeL_lp, Function.comp_apply]

end
end BCMacdonald.Ward

/-! Regularity over a subring for every row and for the full operator.
The boundary parameters and T enter polynomially. Only q,t must
already come from the smaller field. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]
    {D : Subring F} {T a b c d : F} {q t : E}

theorem polynomialRow_span (φ : E →+* F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (r : ℕ) (f : MvPolynomial ℕ E) :
    ScalarSpan φ D (polynomialRow (φ q) (φ t) T (fourNumerL a b c d) r (MvPolynomial.map φ f)) := by
  obtain ⟨w,hw⟩ := rowModel_exists q t r f
  let v : Fin 5 → F := ![T,a,b,c,d]
  have hv : ∀ i, v i ∈ D := by
    intro i
    fin_cases i
    · exact hT
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  obtain ⟨p,hp,he⟩ := assign_row_parameters φ v hv w
  suffices p = polynomialRow (φ q) (φ t) T (fourNumerL a b c d) r (MvPolynomial.map φ f) by
    rw [← this]
    exact hp
  apply MvPolynomial.funext
  intro x
  rw [he, hw.map φ ht ht1 (Sum.elim x v), eval_polynomialRow]
  rfl

theorem wardOperator_span (φ : E →+* F) (hq : φ q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (f : MvPolynomial ℕ E) :
    ScalarSpan φ D (wardOperator hq (φ t) T (fourNumerL a b c d) (MvPolynomial.map φ f)) := by
  obtain ⟨l,hl⟩ := wardD_rows_over φ (u := q) rfl hq f
  let row := fun v : ℕ × MvPolynomial ℕ E =>
    polynomialRow (φ q) (φ t) T (fourNumerL a b c d) (v.1+1) (MvPolynomial.map φ v.2)
  have he : wardOperator hq (φ t) T (fourNumerL a b c d) (MvPolynomial.map φ f) =
      (l.map row).sum := by
    apply MvPolynomial.funext
    intro x
    rw [eval_wardOperator, hl]
    clear hl
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ← ih]
      simp only [row, eval_polynomialRow]
  rw [he]
  clear hl he
  induction l with
  | nil =>
    have h : ScalarSpan φ D (MvPolynomial.map φ 0) := .lift _
    simpa using h
  | cons v l ih =>
    rw [List.map_cons, List.sum_cons]
    exact .add (polynomialRow_span φ ht ht1 hT ha hb hc hd _ _) ih

theorem genericRow_regular (φ : E →+* F) (hφ : ∀ x, φ x ∈ D)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∈ D) (hd : d ∈ D) (n : ℕ) (ks : List ℕ) :
    CoeffOver D (pairProjection F n (genericRow (φ q) (φ t) T a b c d n ks)) := by
  unfold genericRow
  rw [← map_pairProductPoly φ]
  exact (polynomialRow_span φ ht ht1 hT ha hb hc hd _ _).project hφ n

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

theorem rowBound_exists {F : Type*} [Field F] (p : MvPolynomial ℕ F) :
    ∃ n : ℕ, 0 < n ∧ RowBound p n := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1, by omega, (RowBound.const a).mono (by omega)⟩
  | add f g hf hg =>
      obtain ⟨n, hn, hfn⟩ := hf
      obtain ⟨m, hm, hgm⟩ := hg
      let d := max n m
      exact ⟨d, by dsimp [d]; omega,
        (hfn.mono (Nat.le_max_left _ _)).add (hgm.mono (Nat.le_max_right _ _))⟩
  | mul_X f i hf =>
      obtain ⟨n, hn, hfn⟩ := hf
      exact ⟨n+(i+1), by omega, hfn.step i⟩

theorem independent_t_pow {F : Type*} [Field F] [Algebra ℚ F] {q t : F}
    (h : AlgebraicIndependent ℚ ![q,t]) (k : ℕ) (hk : 0 < k) : t^k ≠ 1 := by
  intro hp
  have hi := (boxMon_independent h).injective
  have hpairs : boxMon q t (0,(k : ℤ)) = boxMon q t (0,0) := by
    simp [boxMon, hp]
  have hidx : ((0:ℤ),(k:ℤ)) = (0,0) := hi hpairs
  have hk0 : (k:ℤ) = 0 := congrArg Prod.snd hidx
  omega

end
end BCMacdonald.Ward

/-! Sharp diagram denominator over any subring containing the scalar
field, rank parameter and boundary parameters. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [Preorder ι]
  {q t T a b c d : F} {P : Module.Basis ι F (MvPolynomial ℕ F)}
  {wt : ι → ℕ} {e : ι} {lam : ι → ℕ → ℕ} {cut : ι → ℕ}
  {K : Subfield F} {D : Subring F}

omit [CharZero F] in
theorem boundaryOmega_mem (htK : t ∈ K) (hk : ∀ x ∈ K, x ∈ D)
    (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) :
    boundaryOmega t T a b c d ∈ D := by
  rw [boundaryOmega, div_eq_mul_inv]
  exact D.mul_mem (D.mul_mem (D.pow_mem hT 2)
    (D.mul_mem (D.mul_mem (D.mul_mem ha hb) hc) hd)) (hk _ (K.inv_mem (K.pow_mem htK 2)))

theorem DeletingOperator.regular_entry {hq : q ≠ 0} {δ : ι → F}
    (H : DeletingOperator P (wardOperator hq t T (fourNumerL a b c d)) wt δ e)
    (ht : t ≠ 0) (ht1 : t ≠ 1) (hqK : q ∈ K) (htK : t ∈ K)
    (hk : ∀ x ∈ K, x ∈ D) (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (B : Module.Basis ι K (MvPolynomial ℕ K)) (hP : ∀ i, MvPolynomial.map K.subtype (B i) = P i)
    (i j : ι) (hj : j ∈ H.rows.lower i) : H.rows.entry i j ∈ D := by
  classical
  have hji : j ≠ i := ne_of_apply_ne H.rows.weight (ne_of_lt (H.rows.lt i j hj))
  have hs : ScalarSpan K.subtype D (wardOperator hq t T (fourNumerL a b c d) (P i)) := by
    rw [← hP]
    exact wardOperator_span K.subtype (q := (⟨q,hqK⟩ : K)) (t := (⟨t,htK⟩ : K)) hq
      (fun he => ht (congrArg Subtype.val he)) (fun he => ht1 (congrArg Subtype.val he))
      hT ha hb hc hd (B i)
  have he := hs.coord (φ := K.subtype) (fun (x : K) => hk x x.property) B P hP j
  change P.repr (wardOperator hq t T (fourNumerL a b c d) (P i) - δ i • P i) j ∈ D
  simpa only [map_sub, map_smul, P.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hji, smul_zero, sub_zero] using he

set_option maxHeartbeats 650000 in
theorem DeletingOperator.sharp_ward_bound {hq : q ≠ 0}
    (H : DeletingOperator P (wardOperator hq t T (fourNumerL a b c d)) wt
      (fun i => boxEigen q t (boundaryOmega t T a b c d) (lam i) (cut i)) e)
    (h0 : P e = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ f, H.functional (polynomialRow q t T (fourNumerL a b c d) r f) = 0)
    (hs : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ e → (0,0) ∈ diagramCells (lam i) (cut i))
    (hm : Monotone fun i => diagramCells (lam i) (cut i))
    (hw : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hqK : q ∈ K) (htK : t ∈ K) (hΩ : boundaryOmega t T a b c d ∉ K)
    (hk : ∀ x ∈ K, x ∈ D) (hT : T ∈ D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D)
    (B : Module.Basis ι K (MvPolynomial ℕ K)) (hP : ∀ i, MvPolynomial.map K.subtype (B i) = P i)
    (i : ι) :
    boxDen q t (boundaryOmega t T a b c d) (diagramCells (lam i) (cut i)) *
      H.functional (P i) ∈ D := by
  have ht : t ≠ 0 := h.ne_zero 1
  have ho := boundaryOmega_mem htK hk hT ha hb hc hd
  have he := H.regular_entry ht ht1 hqK htK hk hT ha hb hc hd B hP
  refine H.sharp_of_list hs hne hm hw h hq1 ht1 hqK htK hk ho he i ?_
  obtain ⟨n,hn,hp⟩ := rowBound_exists (P i)
  have hi : ∀ x : K, K.subtype x ∈ D := fun x => hk x x.property
  have h1 : H.functional 1 = 1 := by simpa only [h0] using H.functional_spec.1
  refine ordinary_list_bound hn hq ht ht1 T a b c d H.functional h1 hr ?_
    hqK htK hΩ hk ho (independent_t_pow h) hp ?_
  · intro ks _ _ _
    exact genericRow_regular K.subtype (q := (⟨q,hqK⟩ : K)) (t := (⟨t,htK⟩ : K)) hi
      (fun hx => ht (congrArg Subtype.val hx)) (fun hx => ht1 (congrArg Subtype.val hx))
      hT ha hb hc hd n ks
  · rw [← hP]
    exact ScalarSpan.project hi (.lift (B i)) n

end
end BCMacdonald.Ward

/-! The canonical functional satisfies all rows and the product
bound simultaneously. The shape and type A data are inputs. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F ι : Type*} [Field F] [CharZero F] [DecidableEq F] [Preorder ι]
  {q t s : F} {P : Module.Basis ι F (MvPolynomial ℕ F)}
  {wt : ι → ℕ} {e : ι} {lam : ι → ℕ → ℕ} {cut : ι → ℕ}
  {K : Subfield F} {D : Subring F}

theorem generic_rows_sharp (hs : Transcendental ℚ s) (hsq : s^2 = q)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (H : VertexData P wt lam cut q⁻¹ t) (G : VertexData P wt lam cut q t⁻¹) (h0 : P e = 1)
    (hw : ∀ n, {i | wt i ≤ n}.Finite)
    (hd : ∀ i, Antitone (lam i))
    (hne : ∀ i, i ≠ e → (0,0) ∈ diagramCells (lam i) (cut i))
    (hm : Monotone fun i => diagramCells (lam i) (cut i))
    (hc : ∀ i, (diagramCells (lam i) (cut i)).card = wt i)
    (T a b c d : F) (hqK : q ∈ K) (htK : t ∈ K) (hΩ : boundaryOmega t T a b c d ∉ K)
    (B : Module.Basis ι K (MvPolynomial ℕ K)) (hP : ∀ i, MvPolynomial.map K.subtype (B i) = P i) :
    ∃ L : MvPolynomial ℕ F →ₗ[F] F, (L 1 = 1 ∧
      ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0) ∧
      ∀ D : Subring F, (∀ x ∈ K, x ∈ D) → T ∈ D → a ∈ D → b ∈ D → c ∈ D → d ∈ D →
        ∀ i, boxDen q t (boundaryOmega t T a b c d) (diagramCells (lam i) (cut i)) *
          L (P i) ∈ D := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  have he (i) (hi : i ≠ e) : (diagramCells (lam i) (cut i)).Nonempty := ⟨_, hne i hi⟩
  let A := ward_deleting hq ht ht1 T a b c d H G h0
    (fun i hi => boxEigen_generic h hq1 ht1 hqK htK hΩ (he i hi))
  have hr : ∀ r : ℕ, 0 < r → ∀ f,
      A.functional (polynomialRow q t T (fourNumerL a b c d) r f) = 0 :=
    generic_ward_rows hs hsq h hq1 ht1 H G h0 hw he T a b c d hqK htK hΩ
  refine ⟨A.functional, ⟨?_, hr⟩, ?_⟩
  · simpa only [h0] using A.functional_spec.1
  · intro R hk hT ha hb hC hD
    exact A.sharp_ward_bound h0 hr hd hne hm hc h hq1 ht1 hqK htK hΩ hk hT ha hb hC hD B hP

end
end BCMacdonald.Ward

/-! Read a subring bound as an actual polynomial witness over
the ground field, with variables in the order T,a,b,c,d. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {K : Subfield F}

theorem parameter_witness (T a b c d y : F)
    (h : ∀ D : Subring F, (∀ x ∈ K, x ∈ D) → T ∈ D → a ∈ D → b ∈ D → c ∈ D → d ∈ D → y ∈ D) :
    ∃ w : MvPolynomial (Fin 5) K, aeval ![T,a,b,c,d] w = y := by
  let v : Fin 5 → F := ![T,a,b,c,d]
  let φ : MvPolynomial (Fin 5) K →ₐ[K] F := aeval v
  let D := φ.range.toSubring
  have hk (x : F) (hx : x ∈ K) : x ∈ D := by
    refine ⟨C (⟨x,hx⟩ : K), ?_⟩
    exact aeval_C v (⟨x,hx⟩ : K)
  have he (i : Fin 5) : v i ∈ D := ⟨X i, aeval_X v i⟩
  exact h D hk (he 0) (he 1) (he 2) (he 3) (he 4)

end
end BCMacdonald.Ward
