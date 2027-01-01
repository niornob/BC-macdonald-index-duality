import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Proof.PoleBounds

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

def genericPivot (q t Ω : F) (r k : ℕ) :=
  (∑ j ∈ Finset.range k, t^j) * (1-Ω*q^(r-1)*(t⁻¹)^(k-1))

theorem genericPivot_endpoint {t : F} (ht : t ≠ 0) (q : F) (n r k e : ℕ)
    (hk : k ≤ n) (hk0 : 0 < k) (hr : 0 < r) :
    genericPivot q t (q*t^(2*n+e-1)) r k = finitePivot q t n r k e := by
  unfold genericPivot finitePivot
  congr 1
  have hbound : k-1 ≤ 2*n+e-1 := by omega
  have hsum : 2*n+e-1 = (2*n+e-k)+(k-1) := by omega
  have hexp : t^(2*n+e-1) * (t⁻¹)^(k-1) = t^(2*n+e-k) := by
    calc
      t^(2*n+e-1) * (t⁻¹)^(k-1) =
          t^(2*n+e-k) * (t^(k-1) * (t⁻¹)^(k-1)) := by rw [hsum, pow_add]; ring
      _ = t^(2*n+e-k) * (t * t⁻¹)^(k-1) := by rw [← mul_pow]
      _ = t^(2*n+e-k) := by simp [ht]
  have hqpow : q * q^(r-1) = q^r := by
    calc
      q * q^(r-1) = q^(r-1) * q := mul_comm _ _
      _ = q^((r-1)+1) := (pow_succ q (r-1)).symm
      _ = q^r := by congr 1; omega
  have hprod : q * t^(2*n+e-1) * q^(r-1) * (t⁻¹)^(k-1) =
      q^r * t^(2*n+e-k) := by
    calc
      q * t^(2*n+e-1) * q^(r-1) * (t⁻¹)^(k-1) =
          (q * q^(r-1)) * (t^(2*n+e-1) * (t⁻¹)^(k-1)) := by ring
      _ = q^r * t^(2*n+e-k) := by rw [hqpow, hexp]
  rw [hprod]

theorem genericPivot_affine (q t Ω Ω₀ Ω₁ a b : F) (r k : ℕ)
    (hs : a+b=1) (hw : a*Ω₀+b*Ω₁=Ω) :
    a*genericPivot q t Ω₀ r k + b*genericPivot q t Ω₁ r k =
      genericPivot q t Ω r k := by
  unfold genericPivot
  let S := ∑ j ∈ Finset.range k, t^j
  calc
    a * (S * (1-Ω₀*q^(r-1)*(t⁻¹)^(k-1))) +
        b * (S * (1-Ω₁*q^(r-1)*(t⁻¹)^(k-1))) =
        S * ((a+b) - (a*Ω₀+b*Ω₁)*q^(r-1)*(t⁻¹)^(k-1)) := by ring
    _ = S * (1-Ω*q^(r-1)*(t⁻¹)^(k-1)) := by rw [hs, hw]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

theorem ySumPoly_bound (F : Type*) [Field F] (b d : ℕ) :
    RowBound (ySumPoly F b d) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [ySumPoly]
    by_cases hd : d = 0
    · simpa [hd, ySumPoly] using (RowBound.const (b : F))
    · rw [if_neg hd]
      cases d with
      | zero => contradiction
      | succ k =>
        rw [Nat.succ_sub_one]
        apply (RowBound.var k).sub
        apply RowBound.sum
        intro j hj
        have hjlt : j.val < k + 1 := Finset.mem_range.mp j.property
        exact (RowBound.scalar _ (ih j.val hjlt)).mono (by omega)

theorem pairElemPoly_bound (F : Type*) [Field F] (b k : ℕ) :
    RowBound (pairElemPoly F b k) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [pairElemPoly]
    by_cases hk : k = 0
    · simp [hk, RowBound.one]
    · rw [if_neg hk]
      have hsign (i : ℕ) : (-1 : MvPolynomial ℕ F)^i = C ((-1 : F)^i) := by simp
      rw [hsign]
      apply RowBound.scalar
      apply RowBound.scalar
      apply RowBound.sum
      intro a ha
      by_cases hlt : a.1 < k
      · simp only [dif_pos hlt]
        have hfirst := ih a.1 hlt
        have hsecond := ySumPoly_bound F b a.2
        have hmul := RowBound.mul hfirst hsecond
        have hle : a.1 + a.2 = k := Finset.mem_antidiagonal.mp ha
        rw [hsign, mul_assoc]
        exact (RowBound.scalar _ hmul).mono hle.le
      · simp [dif_neg hlt, RowBound.zero]

theorem pairProductPoly_bound (F : Type*) [Field F] (b : ℕ) (ks : List ℕ) :
    RowBound (pairProductPoly F b ks) ks.sum := by
  induction ks with
  | nil => simp [pairProductPoly,RowBound.one]
  | cons k ks ih =>
    simp only [pairProductPoly, List.map_cons, List.prod_cons, List.sum_cons]
    exact RowBound.mul (pairElemPoly_bound F b k) ih

end
end BCMacdonald.Ward

/-! Recover the generic highest weight from the two finite endpoints.
There are no restrictions on T or on the four independent letters. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {t q : F} {n : ℕ}

def endpointOmega (q t : F) (n e : ℕ) := q * t^(2*n+e-1)

theorem endpoints_distinct (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1) (hn : 0 < n) :
    endpointOmega q t n 0 ≠ endpointOmega q t n 1 := by
  have he : endpointOmega q t n 1 = endpointOmega q t n 0 * t := by
    unfold endpointOmega
    rw [show 2*n+1-1 = 2*n+0-1+1 by omega, pow_succ, mul_assoc]
  have h0 : endpointOmega q t n 0 ≠ 0 := mul_ne_zero hq (pow_ne_zero _ ht)
  rw [he]
  exact fun h => ht1 (mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm))

theorem endpoint_weights (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1) (hn : 0 < n) (Ω : F) :
    ∃ a b : F, a+b=1 ∧ a*endpointOmega q t n 0 + b*endpointOmega q t n 1 = Ω := by
  let x := endpointOmega q t n 0
  let y := endpointOmega q t n 1
  have hnz : x-y ≠ 0 := sub_ne_zero.mpr (endpoints_distinct hq ht ht1 hn)
  refine ⟨(Ω-y)/(x-y),1-(Ω-y)/(x-y),by ring,?_⟩
  change (Ω-y)/(x-y)*x+(1-(Ω-y)/(x-y))*y = Ω
  field_simp
  ring

theorem endpoint_combination (ht : t ≠ 0) (hn : 0 < n) (T A B C D a b : F)
    (hw : a*endpointOmega q t n 0 + b*endpointOmega q t n 1 = boundaryOmega t T A B C D) :
    a*((t^n)^2*(q*t)) + b*((t^n)^2*(q*t^2)) = T^2*(A*B*C*D) := by
  have h0 : endpointOmega q t n 0 * t^2 = (t^n)^2*(q*t) := by
    unfold endpointOmega
    rw [mul_assoc, ← pow_add,show 2*n+0-1+2 = n*2+1 by omega,pow_succ,pow_mul]
    ring
  have h1 : endpointOmega q t n 1 * t^2 = (t^n)^2*(q*t^2) := by
    unfold endpointOmega
    rw [show 2*n+1-1 = n*2 by omega,pow_mul]
    ring
  rw [← h0,← h1,← mul_assoc,← mul_assoc b,← add_mul,hw,boundaryOmega,
    div_mul_cancel₀ _ (pow_ne_zero _ ht)]

variable [CharZero F]

theorem row_two_boundary (ht : t ≠ 0) (ht1 : t ≠ 1) (hn : 0 < n)
    (T A B C₀ D a b : F) (hs : a+b=1)
    (hw : a*endpointOmega q t n 0 + b*endpointOmega q t n 1 = boundaryOmega t T A B C₀ D)
    {r d : ℕ} (hr : 0 < r) {f : MvPolynomial ℕ F} (hf : RowBound f d) :
    RowBound (polynomialRow q t T (fourNumerL A B C₀ D) r f -
      (C a * polynomialRow q t (t^n) (boundaryL q t 0) r f +
       C b * polynomialRow q t (t^n) (boundaryL q t 1) r f)) (d+r-1) := by
  refine polynomialRow_affine q ht ht1 T _ _ (fourNumerL_quartic _ _ _ _)
    (boundaryL_quartic q t 0) (boundaryL_quartic q t 1) a b hs ?_ hr hf
  exact endpoint_combination ht hn T A B C₀ D a b hw

end
end BCMacdonald.Ward

/-! Read a lexicographic leader within a fixed total degree. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def expSize (d : Lex (Fin n →₀ ℕ)) : ℕ := ∑ i, ofLex d i

theorem expSize_le {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)}
    (h : coeff (ofLex d) p ≠ 0) : expSize d ≤ p.totalDegree := by
  have he := le_totalDegree (mem_support_iff.mpr h)
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  exact he

theorem fullColumn_size {d : ℕ} (hd : d < n) :
    expSize (fullColumn n d) = d+1 := by
  let k : Fin n := ⟨d,hd⟩
  have he : (univ.filter fun i : Fin n => i.val ≤ d) = Iic k := by
    ext i
    simp [k,Fin.le_def]
  change (∑ i, setExp (univ.filter fun j : Fin n => j.val ≤ d) i) = d+1
  simp only [he,setExp_apply,← Finset.sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,mul_one,Fin.card_Iic]
  rfl

theorem shapeExp_size (ks : List ℕ) (hk : ∀ i ∈ ks, i < n) :
    expSize (shapeExp n ks) = ks.sum + ks.length := by
  induction ks with
  | nil => simp [expSize,shapeExp]
  | cons i ks ih =>
    have h1 := fullColumn_size (hk i (by simp))
    have h2 := ih (fun j hj => hk j (by simp [hj]))
    have he : expSize (shapeExp n (i::ks)) =
        expSize (fullColumn n i) + expSize (shapeExp n ks) := by
      change (∑ j, (ofLex (fullColumn n i) + ofLex (shapeExp n ks)) j) = _
      simp only [expSize,Finsupp.add_apply,sum_add_distrib]
    rw [he,h1,h2,List.sum_cons,List.length_cons]
    omega

theorem LexBound.cancel_left {p u : MvPolynomial (Fin n) F} {d b : Lex (Fin n →₀ ℕ)}
    {c : F} (h : LexBound (u*p) (b+d) c)
    (hu : u.supDegree toLex = b) (hu1 : u.leadingCoeff toLex = 1) :
    LexBound p d c := by
  have hle : p.supDegree toLex ≤ d := by
    by_cases hz : p = 0
    · subst p
      simp
    have hu0 := (leadingCoeff_eq_zero toLex.injective).not.mp (hu1.trans_ne one_ne_zero)
    have hm := mul_ne_zero (hu1.trans_ne one_ne_zero) ((leadingCoeff_eq_zero toLex.injective).not.mpr hz)
    have h1 := h.1
    rw [supDegree_mul toLex.injective toLex_add hm hu0 hz,hu] at h1
    exact le_of_add_le_add_left h1
  have hp : LexBound p d (coeff (ofLex d) p) := ⟨hle,rfl⟩
  have he := ((LexBound.of_leader hu hu1).mul hp).2
  rw [one_mul] at he
  exact ⟨hle,he.symm.trans h.2⟩

theorem LexBound.scale {p : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)}
    {c : F} (h : LexBound p d c) (a : F) : LexBound (C a * p) d (a*c) := by
  have hc : LexBound (C a : MvPolynomial (Fin n) F) 0 a :=
    LexBound.of_leader (supDegree_toLex_C a) (leadingCoeff_toLex_C a)
  simpa only [zero_add] using hc.mul h

def GradeBound (p : MvPolynomial (Fin n) F) (d : Lex (Fin n →₀ ℕ)) (c : F) : Prop :=
  p.totalDegree ≤ expSize d ∧ coeff (ofLex d) p = c ∧
    ∀ z, expSize d = expSize z → d < z → coeff (ofLex z) p = 0

theorem grade_of_approx {p u v : MvPolynomial (Fin n) F} {d : Lex (Fin n →₀ ℕ)}
    {c v₀ : F} (hu : LexBound u d c) (hv : LexBound v d v₀)
    (a b : F) (hp : p.totalDegree ≤ expSize d)
    (hl : (p - (C a * u + C b * v)).totalDegree < expSize d) :
    GradeBound p d (a*c + b*v₀) := by
  have hc (z : Lex (Fin n →₀ ℕ)) (hz : expSize d = expSize z) :
      coeff (ofLex z) p = a*coeff (ofLex z) u + b*coeff (ofLex z) v := by
    have he : coeff (ofLex z) (p - (C a * u + C b * v)) = 0 := by
      by_contra hn
      exact hl.not_ge (hz.le.trans (expSize_le hn))
    rwa [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,sub_eq_zero] at he
  refine ⟨hp,by rw [hc _ rfl,hu.2,hv.2],fun z hz hlt => ?_⟩
  rw [hc _ hz,coeff_above (hu.1.trans_lt hlt),coeff_above (hv.1.trans_lt hlt)]
  simp

end
end BCMacdonald.Ward

/-! The ordinary triangular pivot of §5, using two finite rows and
interpolation in Ω. This works even when the displayed pivot is zero. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {q t : F}

theorem endpoint_lex (hn : 0 < n) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (q : F) {e : ℕ} (he : e = 0 ∨ e = 1) (ks : List ℕ)
    (hr : 0 < ks.length) (hk : ∀ i ∈ ks, i < n) :
    LexBound (pairProjection F n (endpointRow q t n e ks.length ks))
      (shapeExp n ks) ((1-t)*finitePivot q t n ks.length (tiedCount n ks) e) := by
  have H := (clearedRow_lex q t e ks hn hr hk).scale (1-t)
  rw [← endpoint_cleared hn ht ht1 q he] at H
  obtain ⟨hu,hu1⟩ := deltaOn_leader F (univ : Finset (Fin n))
  rw [stairs_univ] at hu
  exact H.cancel_left hu hu1

def genericRow (q t T a b c d : F) (n : ℕ) (ks : List ℕ) :=
  polynomialRow q t T (fourNumerL a b c d) ks.length (pairProductPoly F (n-1) ks)

theorem genericRow_bound (q : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T a b c d : F) (n : ℕ) (ks : List ℕ) :
    RowBound (genericRow q t T a b c d n ks) (ks.sum + ks.length) :=
  polynomialRow_bound q ht ht1 T (fourNumerL_quartic a b c d) _
    (pairProductPoly_bound F (n-1) ks)

theorem genericRow_pivot (hn : 0 < n) (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T a b c d : F) (ks : List ℕ) (hr : 0 < ks.length) (hk : ∀ i ∈ ks, i < n) :
    GradeBound (pairProjection F n (genericRow q t T a b c d n ks))
      (shapeExp n ks) ((1-t) * genericPivot q t (boundaryOmega t T a b c d)
        ks.length (tiedCount n ks)) := by
  obtain ⟨u,v,hs,hw⟩ := endpoint_weights hq ht ht1 hn (boundaryOmega t T a b c d)
  have hl := (row_two_boundary ht ht1 hn T a b c d u v hs hw hr
    (pairProductPoly_bound F (n-1) ks)).pair_degree n
  have hC (s : F) : pairProjection F n (C s) = C s := by simp [pairProjection]
  rw [map_sub,map_add,map_mul,hC,map_mul,hC] at hl
  have hp := (genericRow_bound q ht ht1 T a b c d n ks).pair_degree n
  obtain ⟨hpos,hlim⟩ := tied_bounds n ks hn
  have he := genericPivot_affine q t _ _ _ u v ks.length (tiedCount n ks) hs hw
  unfold endpointOmega at he
  rw [genericPivot_endpoint ht q n _ _ 0 hlim hpos hr,
    genericPivot_endpoint ht q n _ _ 1 hlim hpos hr] at he
  rw [← he,mul_add,mul_left_comm (1-t) u,mul_left_comm (1-t) v]
  refine grade_of_approx (endpoint_lex hn ht ht1 q (Or.inl rfl) ks hr hk)
    (endpoint_lex hn ht ht1 q (Or.inr rfl) ks hr hk) u v ?_ ?_
  · rw [shapeExp_size ks hk]
    exact hp
  · rw [shapeExp_size ks hk]
    exact lt_of_le_of_lt hl (by omega)

end
end BCMacdonald.Ward

/-! Recover the first n power sums in the subalgebra generated
by the n elementary lifts. Newton's identity is triangular with
invertible diagonal in characteristic zero. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

def elemLift (F : Type*) [Field F] (n : ℕ) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial ℕ F :=
  aeval fun i => pairElemPoly F n (i.val+1)

omit [CharZero F] in
theorem pairElem_in_range (F : Type*) [Field F] {k : ℕ} (hk : k ≤ n) :
    pairElemPoly F n k ∈ (elemLift F n).range := by
  cases k with
  | zero =>
    rw [pairElemPoly,if_pos rfl]
    exact Subalgebra.one_mem _
  | succ k =>
    exact ⟨X (⟨k,hk⟩ : Fin n),by simp [elemLift]⟩

theorem ySum_in_range (F : Type*) [Field F] [CharZero F] {k : ℕ} (hk : k ≤ n) :
    ySumPoly F n k ∈ (elemLift F n).range := by
  let S := (elemLift F n).range
  change ySumPoly F n k ∈ S
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · rw [ySumPoly,if_pos hz]
      exact S.algebraMap_mem _
    let g (a : ℕ × ℕ) : MvPolynomial ℕ F :=
      if a.1 < k then (-1)^a.1 * pairElemPoly F n a.1 * ySumPoly F n a.2 else 0
    have H := pairElem_in_range F hk
    have hsum : ∑ a ∈ antidiagonal k, g a ∈ S := by
      have he : pairElemPoly F n k =
          C ((k:F)⁻¹) * ((-1)^(k+1) * ∑ a ∈ antidiagonal k, g a) := by
        rw [pairElemPoly,if_neg hz]
        simp only [g,dite_eq_ite]
      have h := S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) (k+1))
        (S.mul_mem (S.algebraMap_mem (k:F)) H)
      change (-1 : MvPolynomial ℕ F)^(k+1) * (C (k:F) * pairElemPoly F n k) ∈ S at h
      rw [he,← mul_assoc (C (k:F)),← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hz),
        map_one,one_mul,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at h
      exact h
    have he : (0,k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
    rw [← add_sum_erase _ _ he] at hsum
    have hl : ∑ a ∈ (antidiagonal k).erase (0,k), g a ∈ S := by
      refine S.sum_mem fun a ha => ?_
      obtain ⟨hneq,hm⟩ := mem_erase.mp ha
      have hadd := mem_antidiagonal.mp hm
      have hpos : a.1 ≠ 0 := fun h0 => hneq (Prod.ext h0 (by omega))
      unfold g
      split
      · exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
          (pairElem_in_range F (by omega))) (ih _ (by omega) (by omega))
      · exact S.zero_mem
    have h0 := S.sub_mem hsum hl
    rw [add_sub_cancel_right] at h0
    simpa [g,Nat.pos_of_ne_zero hz,show pairElemPoly F n 0 = 1 by rw [pairElemPoly,if_pos rfl]] using h0

theorem X_in_elemLift (F : Type*) [Field F] [CharZero F] {k : ℕ} (hk : k < n) :
    X k ∈ (elemLift F n).range := by
  let S := (elemLift F n).range
  have he := ySum_in_range F (show k+1 ≤ n from hk)
  rw [ySumPoly,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one] at he
  have hl : ∑ j ∈ (range (k+1)).attach,
      C ((cheb (2:F) 1 0 (k+1)).coeff j.val) * ySumPoly F n j.val ∈ S := by
    refine S.sum_mem fun j _ => S.mul_mem (S.algebraMap_mem _) (ySum_in_range F ?_)
    exact (mem_range.mp j.property).le.trans hk
  simpa only [sub_add_cancel] using S.add_mem he hl

theorem RowBound.mem_elemLift {p : MvPolynomial ℕ F} {d : ℕ}
    (h : RowBound p d) (hd : d ≤ n) : p ∈ (elemLift F n).range := by
  let S := (elemLift F n).range
  induction h with
  | const a => exact S.algebraMap_mem a
  | add _ _ h1 h2 => exact S.add_mem (h1 hd) (h2 hd)
  | step i _ h => exact S.mul_mem (h (by omega)) (X_in_elemLift F (by omega))
  | mono _ hle h => exact h (hle.trans hd)

end
end BCMacdonald.Ward

/-! No relation among power sums of weight at most n is introduced
by specializing to n reciprocal pairs. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

theorem projection_elementary (F : Type*) [Field F] [CharZero F] (hn : 0 < n) (k : ℕ) :
    pairProjection F n (pairElemPoly F n k) = esymm (Fin n) F k := by
  apply pairY_ext hn (two_ne_zero : (2:F) ≠ 0) (by norm_num)
  intro a L
  rw [eval_pairProjection a L.pair]
  have he := eval_pairElemPoly univ a L.pair k
  rw [card_univ,Fintype.card_fin] at he
  rw [he]
  simp only [esymm,map_sum,map_prod,eval_X,elemOn]

theorem projection_elemLift (hn : 0 < n) (p : MvPolynomial (Fin n) F) :
    pairProjection F n (elemLift F n p) = (esymmAlgHom (Fin n) F n p).val := by
  rw [esymmAlgHom_apply]
  induction p using MvPolynomial.induction_on with
  | C a => simp [elemLift,pairProjection]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X]
    rw [elemLift,aeval_X,projection_elementary F hn]

theorem RowBound.projection_injective (hn : 0 < n) {p q : MvPolynomial ℕ F}
    {d e : ℕ} (hp : RowBound p d) (hq : RowBound q e) (hd : d ≤ n) (he : e ≤ n)
    (h : pairProjection F n p = pairProjection F n q) : p = q := by
  obtain ⟨u,rfl⟩ := hp.mem_elemLift hd
  obtain ⟨v,rfl⟩ := hq.mem_elemLift he
  change pairProjection F n (elemLift F n u) = pairProjection F n (elemLift F n v) at h
  rw [projection_elemLift hn,projection_elemLift hn] at h
  have huv : u = v := esymmAlgHom_fin_injective F le_rfl (Subtype.ext h)
  rw [huv]

theorem RowBound.projection_symmetric (hn : 0 < n) {p : MvPolynomial ℕ F}
    {d : ℕ} (hp : RowBound p d) (hd : d ≤ n) : IsSymmetric (pairProjection F n p) := by
  obtain ⟨u,rfl⟩ := hp.mem_elemLift hd
  change IsSymmetric (pairProjection F n (elemLift F n u))
  rw [projection_elemLift hn]
  exact (esymmAlgHom (Fin n) F n u).property

end
end BCMacdonald.Ward

/-! Lexicographic elimination within one degree. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {n l : ℕ} {p : MvPolynomial (Fin n) F}

theorem symmetric_component (hp : p.IsSymmetric) (l : ℕ) :
    (homogeneousComponent l p).IsSymmetric := by
  intro σ
  have he (z : Fin n →₀ ℕ) : (Finsupp.mapDomain σ z).degree = z.degree := by
    simp only [Finsupp.degree_eq_sum,Finsupp.mapDomain_equiv_apply]
    exact Equiv.sum_comp σ.symm _
  ext m
  have hm : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm m) = m := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  have hc : coeff (Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm m)) p =
      coeff (Finsupp.mapDomain σ.symm m) p := by
    conv_lhs => rw [← hp σ, coeff_rename_mapDomain _ σ.injective]
  rw [← hm,coeff_rename_mapDomain _ σ.injective,coeff_homogeneousComponent,
    coeff_homogeneousComponent,he,hc]

theorem GradeBound.lex {d : Lex (Fin n →₀ ℕ)} {c : F}
    (h : GradeBound p d c) (hl : expSize d = l) :
    LexBound (homogeneousComponent l p) d c := by
  subst l
  constructor
  · apply Finset.sup_le
    intro m hm
    by_contra! hlt
    have hc := mem_support_iff.mp hm
    rw [coeff_homogeneousComponent] at hc
    split at hc
    next he =>
      rw [Finsupp.degree_eq_sum] at he
      exact hc (h.2.2 (toLex m) he.symm hlt)
    next => exact hc rfl
  · rw [coeff_homogeneousComponent,Finsupp.degree_eq_sum,expSize,if_pos rfl,h.2.1]

theorem lowered_degree (hl : p.totalDegree ≤ l+1) (hz : homogeneousComponent (l+1) p = 0) :
    p.totalDegree ≤ l := by
  apply Finset.sup_le
  intro m hm
  have h1 := (le_totalDegree hm).trans hl
  change m.degree ≤ l
  change m.degree ≤ l+1 at h1
  by_contra! h2
  have he : m.degree = l+1 := by omega
  have hc := congrArg (coeff m) hz
  rw [coeff_homogeneousComponent,if_pos he,coeff_zero] at hc
  exact mem_support_iff.mp hm hc

theorem component_shape (hp : p.IsSymmetric) (hne : homogeneousComponent (l+1) p ≠ 0) :
    ∃ ks : List ℕ, 0 < ks.length ∧ (∀ d ∈ ks, d < n) ∧
      shapeExp n ks = (homogeneousComponent (l+1) p).supDegree toLex ∧
      ks.sum + ks.length = l+1 := by
  let z := (homogeneousComponent (l+1) p).supDegree toLex
  have hc := (leadingCoeff_eq_zero toLex.injective).not.mpr hne
  rw [leadingCoeff_toLex,coeff_homogeneousComponent] at hc
  have he : (ofLex z).degree = l+1 := by
    by_contra hn
    exact hc (if_neg hn)
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at he
    simp at he
  obtain ⟨ks,hr,hk,hs⟩ := shape_cover (symmetric_component hp (l+1)).antitone_supDegree hz
  refine ⟨ks,hr,hk,hs,?_⟩
  rw [← shapeExp_size ks hk,hs]
  rw [Finsupp.degree_eq_sum] at he
  exact he

end
end BCMacdonald.Ward

/-! Elimination over any subring in which the projected rows have
coefficients and all the displayed pivots are units. -/
namespace BCMacdonald.Ward
open AddMonoidAlgebra MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n l : ℕ}

def CoeffOver (A : Subring F) (p : MvPolynomial (Fin n) F) := ∀ m, coeff m p ∈ A

omit [CharZero F] in
theorem CoeffOver.component_lead {A : Subring F} {p : MvPolynomial (Fin n) F}
    (h : CoeffOver A p) (l : ℕ) :
    (homogeneousComponent l p).leadingCoeff toLex ∈ A := by
  rw [leadingCoeff_toLex,coeff_homogeneousComponent]
  split
  · exact h _
  · exact A.zero_mem

omit [CharZero F] in
theorem CoeffOver.subtract {A : Subring F} {p u : MvPolynomial (Fin n) F}
    (h : CoeffOver A p) (hu : CoeffOver A u) {a : F} (ha : a ∈ A) :
    CoeffOver A (p - C a * u) := by
  intro m
  rw [coeff_sub,coeff_C_mul]
  exact A.sub_mem (h _) (A.mul_mem ha (hu _))

theorem regular_of_pivots (hn : 0 < n) (A : Subring F)
    (L : MvPolynomial ℕ F →ₗ[F] F) (h1 : L 1 = 1)
    (row : List ℕ → MvPolynomial ℕ F) (pivot : List ℕ → F)
    (hrow : ∀ ks : List ℕ, 0 < ks.length → (∀ i ∈ ks, i < n) → ks.sum + ks.length ≤ n →
      RowBound (row ks) n ∧ CoeffOver A (pairProjection F n (row ks)) ∧ L (row ks) = 0 ∧
      GradeBound (pairProjection F n (row ks)) (shapeExp n ks) (pivot ks) ∧
      pivot ks ≠ 0 ∧ (pivot ks)⁻¹ ∈ A)
    (p : MvPolynomial ℕ F) (hp : RowBound p n) (hc : CoeffOver A (pairProjection F n p))
    (hl : (pairProjection F n p).totalDegree ≤ l) (hln : l ≤ n) : L p ∈ A := by
  induction l generalizing p with
  | zero =>
    let a := coeff 0 (pairProjection F n p)
    have he : p = C a := by
      apply hp.projection_injective hn (RowBound.const a) le_rfl (Nat.zero_le _)
      rw [show pairProjection F n (C a) = C a by simp [pairProjection]]
      exact totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hl)
    have ha : a ∈ A := hc 0
    rw [he,show (C a : MvPolynomial ℕ F) = a • 1 by rw [smul_eq_C_mul,mul_one],
      map_smul,h1,smul_eq_mul,mul_one]
    exact ha
  | succ l lower =>
    induction hd : (homogeneousComponent (l+1) (pairProjection F n p)).supDegree toLex
        using WellFoundedLT.induction generalizing p with
    | _ m ih =>
      subst m
      by_cases hz : homogeneousComponent (l+1) (pairProjection F n p) = 0
      · exact lower p hp hc (lowered_degree hl hz) (by omega)
      obtain ⟨ks,hr,hk,hs,hsize⟩ := component_shape (hp.projection_symmetric hn le_rfl) hz
      obtain ⟨hb,ha,hk0,hg,hnz,hi⟩ := hrow ks hr hk (hsize.le.trans hln)
      let top := homogeneousComponent (l+1) (pairProjection F n p)
      let c := top.leadingCoeff toLex * (pivot ks)⁻¹
      have hca : c ∈ A := A.mul_mem (hc.component_lead _) hi
      have hcm : c * pivot ks = top.leadingCoeff toLex := by
        unfold c
        rw [mul_assoc,inv_mul_cancel₀ hnz,mul_one]
      have hsz := (shapeExp_size ks hk).trans hsize
      have he := (hg.lex hsz).scale c
      rw [hs,hcm] at he
      have hne : top.leadingCoeff toLex ≠ 0 :=
        (leadingCoeff_eq_zero toLex.injective).not.mpr hz
      let g := p - C c * row ks
      have hgb : RowBound g n := hp.sub (hb.scalar c)
      have hge : pairProjection F n g = pairProjection F n p - C c * pairProjection F n (row ks) := by
        rw [show g = p - C c * row ks from rfl,map_sub,map_mul]
        simp [pairProjection]
      have hga : CoeffOver A (pairProjection F n g) := by
        rw [hge]
        exact hc.subtract ha hca
      have hgl : (pairProjection F n g).totalDegree ≤ l+1 := by
        rw [hge]
        refine (totalDegree_sub _ _).trans (max_le hl ((totalDegree_mul _ _).trans ?_))
        rw [totalDegree_C,zero_add,← hsz]
        exact hg.1
      have hL : L g = L p := by
        unfold g
        rw [← smul_eq_C_mul,map_sub,map_smul,hk0,smul_zero,sub_zero]
      rw [← hL]
      have hdrop := supDegree_sub_lt_of_leadingCoeff_eq toLex.injective
        (he.degree hne).symm (show top.leadingCoeff toLex =
          (C c * homogeneousComponent (l+1) (pairProjection F n (row ks))).leadingCoeff toLex by
          conv_rhs => rw [leadingCoeff_toLex,he.degree hne]
          exact he.2.symm)
      have hcomp : homogeneousComponent (l+1) (pairProjection F n g) =
          homogeneousComponent (l+1) (pairProjection F n p) -
            C c * homogeneousComponent (l+1) (pairProjection F n (row ks)) := by
        rw [hge,map_sub,homogeneousComponent_C_mul]
      rw [← hcomp] at hdrop
      rcases hdrop with hlt | hzero
      · exact ih _ hlt g hgb hga hgl rfl
      · exact lower g hgb hga (lowered_degree hgl (by rw [hcomp,hzero,sub_self])) (by omega)

end
end BCMacdonald.Ward

/-! First pole restriction in §5. Away from the ordinary pivots
all moments are regular provided the row coefficients are regular. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {q t : F}

theorem generic_rows_regular (hn : 0 < n) (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T a b c d : F) (A : Subring F) (L : MvPolynomial ℕ F →ₗ[F] F) (h1 : L 1 = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0)
    (hc : ∀ ks : List ℕ, 0 < ks.length → (∀ i ∈ ks, i < n) → ks.sum + ks.length ≤ n →
      CoeffOver A (pairProjection F n (genericRow q t T a b c d n ks)))
    (hu : ∀ r k : ℕ, 0 < r → r ≤ n → 0 < k → k ≤ n →
      (1-t) * genericPivot q t (boundaryOmega t T a b c d) r k ≠ 0 ∧
        ((1-t) * genericPivot q t (boundaryOmega t T a b c d) r k)⁻¹ ∈ A)
    {p : MvPolynomial ℕ F} (hp : RowBound p n)
    (ha : CoeffOver A (pairProjection F n p)) : L p ∈ A := by
  refine regular_of_pivots hn A L h1 (genericRow q t T a b c d n)
    (fun ks => (1-t) * genericPivot q t (boundaryOmega t T a b c d)
      ks.length (tiedCount n ks)) ?_ p hp ha (hp.pair_degree n) le_rfl
  intro ks hl hk hsize
  obtain ⟨hk0,hkn⟩ := tied_bounds n ks hn
  exact ⟨(genericRow_bound q ht ht1 T a b c d n ks).mono hsize, hc ks hl hk hsize,
    hr _ hl _,genericRow_pivot hn hq ht ht1 T a b c d ks hl hk,hu _ _ hl (by omega) hk0 hkn⟩

end
end BCMacdonald.Ward

/-! The only denominators required for the ordinary elimination
are inverses of box factors centred at q⁻ᴶtᴵ with I,J < n. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q t Ω : F}

theorem genericPivot_unit (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K) (hΩ : Ω ∉ K)
    (A : Subring F) (hk : ∀ x ∈ K, x ∈ A)
    (r k : ℕ) (htk : t^k ≠ 1)
    (hu : ((q^(r-1))⁻¹*t^(k-1)-Ω)⁻¹ ∈ A) :
    (1-t) * genericPivot q t Ω r k ≠ 0 ∧ ((1-t) * genericPivot q t Ω r k)⁻¹ ∈ A := by
  let z := q^(r-1)*(t⁻¹)^(k-1)
  let c := (1-t) * (∑ j ∈ range k, t^j)
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (inv_ne_zero ht))
  have hzK : z ∈ K := K.mul_mem (K.pow_mem hqK _) (K.pow_mem (K.inv_mem htK) _)
  have hcK : c ∈ K := K.mul_mem (K.sub_mem K.one_mem htK)
    (K.sum_mem fun j _ => K.pow_mem htK _)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ht1.symm) fun he => ?_
    have hg := geom_sum_mul_neg t k
    rw [he,zero_mul] at hg
    exact htk (sub_eq_zero.mp hg.symm).symm
  have he : (1-t) * genericPivot q t Ω r k = c * z * (z⁻¹-Ω) := by
    rw [genericPivot,← mul_assoc, mul_assoc c z,mul_sub z, mul_inv_cancel₀ hz,
      mul_comm z Ω,mul_assoc Ω]
  rw [he]
  have hu' : (z⁻¹-Ω)⁻¹ ∈ A := by
    simpa only [z,mul_inv,inv_pow,inv_inv] using hu
  constructor
  · exact mul_ne_zero (mul_ne_zero hc hz) (sub_ne_zero.mpr
      fun h => hΩ (h ▸ K.inv_mem hzK))
  · rw [mul_inv]
    exact A.mul_mem (hk _ (K.inv_mem (K.mul_mem hcK hzK))) hu'

variable [CharZero F] {n : ℕ}

theorem generic_rows_box_regular (hn : 0 < n) (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T a b c d : F) (A : Subring F) (L : MvPolynomial ℕ F →ₗ[F] F) (h1 : L 1 = 1)
    (hr : ∀ r : ℕ, 0 < r → ∀ f, L (polynomialRow q t T (fourNumerL a b c d) r f) = 0)
    (hc : ∀ ks : List ℕ, 0 < ks.length → (∀ i ∈ ks, i < n) → ks.sum + ks.length ≤ n →
      CoeffOver A (pairProjection F n (genericRow q t T a b c d n ks)))
    {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K) (hΩ : boundaryOmega t T a b c d ∉ K)
    (hk : ∀ x ∈ K, x ∈ A) (htk : ∀ k : ℕ, 0 < k → t^k ≠ 1)
    (hu : ∀ I J : ℕ, I < n → J < n → ((q^J)⁻¹*t^I-boundaryOmega t T a b c d)⁻¹ ∈ A)
    {p : MvPolynomial ℕ F} (hp : RowBound p n)
    (ha : CoeffOver A (pairProjection F n p)) : L p ∈ A := by
  refine generic_rows_regular hn hq ht ht1 T a b c d A L h1 hr hc ?_ hp ha
  intro r k hr0 hrn hk0 hkn
  exact genericPivot_unit hq ht ht1 hqK htK hΩ A hk r k (htk k hk0)
    (hu (k-1) (r-1) (by omega) (by omega))

end
end BCMacdonald.Ward
