import Mathlib.FieldTheory.RatFunc.Basic
import Proof.RemovablePoles

/-! Regularity and zeros of the reduced numerator and denominator of
the original rational function of the independent rank. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

def RankZeros (s t : K) (δ : ℕ) (i : ColShape) (M : RatFunc K) : Prop :=
  ∀ k l : ℕ, M.denom.eval (t^k * (s⁻¹)^l) ≠ 0 ∧
    (l < i.row (2*k+δ) → M.num.eval (t^k * (s⁻¹)^l) = 0)

theorem rank_path_value (hs : s^2 = q) (hb : ∀ i, b i ≠ 0)
    (A : LineSystem q t T b) (hT : T ≠ 0) (x : ℕ → K) (i : ColShape)
    {v : K} (hv : Regular (A.valD (translateP x (monicP A.independent i))) v) :
    let M := rankMoment hs A.independent hb x i
    M.denom.eval T ≠ 0 ∧ M.num.eval T = v * M.denom.eval T := by
  rw [← rank_path_map hs hb A x i (rankScale hT) (rankScale_C hT) (rankScale_X hT)] at hv
  exact rank_regular_num (rankScale hT) (rankScale_C hT) (rankScale_X hT) hv

theorem rank_target_zeros (p : Parameters q t) (ha : AlgebraicIndependent ℚ ![q,t])
    (hs : s ≠ 0) (hsq : s^2 = q) (hn : ∀ i, b i ≠ 0) {δ : ℕ}
    (hb : b 0*b 2 = t*s) (hc : b 1*b 3*t^δ = t*s) (hd : δ ≤ 1) (x : ℕ → K)
    (hsh : ∀ e : ℕ, e ≤ 1 → LineShifts q t b x δ e) (i : ColShape) :
    RankZeros s t δ i (rankMoment hsq ha hn x i) := by
  intro k l
  let m := l/2
  let e := l%2
  have he : e ≤ 1 := by unfold e; omega
  have hl : l = m+m+e := by unfold m e; omega
  have ht := mixedTarget_ne p.t_ne hs k m e
  have ho : tupleOmega t (mixedTarget t s k m e) b ≠ 0 := by
    rw [mixedTarget_omega p.t_ne hsq b hb hc]
    exact poleValue_nonzero p _ _ _
  let A : LineSystem q t (mixedTarget t s k m e) b := ⟨ha,⟨s,hsq⟩,ho⟩
  rw [hl,← mixedTarget_eq,two_mul]
  obtain ⟨v,hv⟩ := mixed_target_regular p hs hsq hn hb hc hd he x A i
  refine ⟨(rank_path_value hsq hn A ht x i hv).1,fun hout => ?_⟩
  have hz := mixed_target_zero p hs hsq hn hb hc hd he x (hsh e he) A i hout
  exact (rank_path_value hsq hn A ht x i hz).2.trans (zero_mul _)

end
end BCMacdonald.Ward

/-! Reflection of zeros and nonpoles at the opposite square root. -/
namespace BCMacdonald.Ward
open Pole Grid Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {q t T s : K} {b : Fin 4 → K}

omit [CharZero K] in
theorem rankNeg_poly (p : K[X]) :
    rankNeg K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (-X)) := by
  induction p using Polynomial.induction_on' with
  | add p r a d => rw [map_add,map_add,a,d,add_comp,map_add]
  | monomial n a =>
    simp [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, rankNeg_C, rankNeg_X]

omit [CharZero K] in
theorem rank_sign_eval {M : RatFunc K} {z : K}
    (hm : M = RatFunc.C z * rankNeg K M) (a : K) :
    M.num.eval a * M.denom.eval (-a) = z * M.num.eval (-a) * M.denom.eval a := by
  let j := algebraMap K[X] (RatFunc K)
  have he : j M.num = M * j M.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero M))).mp M.num_div_denom
  have hn := congrArg (rankNeg K) he
  rw [map_mul,rankNeg_poly,rankNeg_poly] at hn
  have hp : M.num * M.denom.comp (-X) = C z * M.num.comp (-X) * M.denom := by
    apply RatFunc.algebraMap_injective
    rw [map_mul,map_mul,map_mul,RatFunc.algebraMap_C,hn,he,← mul_assoc,← hm]
    ring
  simpa only [eval_mul,eval_comp,eval_neg,eval_X,eval_C] using congrArg (eval a) hp

omit [CharZero K] in
theorem rank_sign_at {M : RatFunc K} {z : K} (hz : z ≠ 0)
    (hm : M = RatFunc.C z * rankNeg K M) {a : K} (hd : M.denom.eval a ≠ 0) :
    M.denom.eval (-a) ≠ 0 ∧ (M.num.eval a = 0 → M.num.eval (-a) = 0) := by
  have he := rank_sign_eval hm a
  have h (hh : M.num.eval a * M.denom.eval (-a) = 0) : M.num.eval (-a) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans hh)).resolve_right hd)).resolve_left hz
  have hc : M.num.eval (-a) ≠ 0 ∨ M.denom.eval (-a) ≠ 0 := by
    simpa only [aeval_def] using (aeval_ne_zero_of_isCoprime (RatFunc.isCoprime_num_denom M) (-a))
  exact ⟨fun h0 => (hc.resolve_right (not_not.mpr h0)) (h (by rw [h0,mul_zero])),
    fun h0 => h (by rw [h0,zero_mul])⟩

omit [CharZero K] in
theorem RankZeros.both {δ : ℕ} {i : ColShape} {M : RatFunc K} {z : K}
    (h : RankZeros s t δ i M) (hz : z ≠ 0) (hm : M = RatFunc.C z * rankNeg K M)
    (k l : ℕ) (u : Bool) :
    let a := (if u then 1 else -1) * (t^k * (s⁻¹)^l)
    M.denom.eval a ≠ 0 ∧ (l < i.row (2*k+δ) → M.num.eval a = 0) := by
  obtain ⟨hd,hn⟩ := h k l
  obtain ⟨hd',hn'⟩ := rank_sign_at hz hm hd
  cases u
  · simpa only [Bool.false_eq_true, if_false,neg_one_mul] using And.intro hd' (hn' ∘ hn)
  · simpa only [if_true,one_mul] using And.intro hd hn

end
end BCMacdonald.Ward

/-! Each removable pair of signed roots gives two zeros of the
cancelled factor. This is separate from the zeros of the reduced
numerator, even when the locations overlap. -/
namespace BCMacdonald.Ward
open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {s q t : K} {M : RatFunc K} {δ : ℕ}

theorem rank_removed_scalar (hq : q ≠ 0) (ht : t ≠ 0) (hs : s^2 = q)
    (k l δ : ℕ) (u : Bool) :
    ((if u then 1 else -1) * (t^(k+δ) * (s⁻¹)^(l+1)))^2 *
      (q/t^δ * boxWeight q t (2*k+δ,l)) = 1 := by
  have he : (if u then (1:K) else -1)^2 = 1 := by cases u <;> simp
  rw [mul_pow,he,one_mul,mul_pow,← pow_mul (s⁻¹),mul_comm (l+1) 2,pow_mul,
    inv_pow s 2,hs,inv_pow q,boxWeight]
  simp only [inv_pow, pow_add, two_mul,pow_one]
  field_simp

theorem rank_removed_root (hq : q ≠ 0) (ht : t ≠ 0) (hs : s^2 = q)
    (i : ColShape) (k l δ : ℕ) (u : Bool) (hc : l < i.row (2*k+δ)) :
    (rankDenPoly q t (q/t^δ) (diagramCells i.row i.size)).eval
      ((if u then 1 else -1) * (t^(k+δ) * (s⁻¹)^(l+1))) = 0 := by
  rw [rankDenPoly,eval_prod]
  apply prod_eq_zero ((i.cell_iff _ _).mpr hc)
  rw [eval_sub,eval_one,eval_mul,eval_pow,eval_X,eval_C,rank_removed_scalar hq ht hs,sub_self]

theorem RankZeros.removed {i : ColShape} {z : K}
    (h : RankZeros s t δ i M) (hz : z ≠ 0) (hm : M = RatFunc.C z * rankNeg K M)
    (hq : q ≠ 0) (ht : t ≠ 0) (hs : s^2 = q)
    {B : K[X]} (hb : rankDenPoly q t (q/t^δ) (diagramCells i.row i.size) = M.denom * B)
    (k l : ℕ) (u : Bool) (hc : l < i.row (2*k+δ)) :
    B.eval ((if u then 1 else -1) * (t^(k+δ) * (s⁻¹)^(l+1))) = 0 := by
  have he := rank_removed_root hq ht hs i k l δ u hc
  rw [hb,eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (h.both hz hm (k+δ) (l+1) u).1

theorem grid_degree_lower {ι : Type*} [Fintype ι] {p : K[X]} (hp : p ≠ 0)
    {g : ι → K} (hg : Function.Injective g) (hr : ∀ i, p.eval (g i) = 0) :
    Fintype.card ι ≤ p.natDegree := by
  exact le_of_not_gt fun h => hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hg hr h)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] {g h : ι → K} {p a b : K[X]}

theorem split_degree (hp : p = a*b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (hz : ∀ i, a.eval (g i) = 0) (hw : ∀ i, b.eval (h i) = 0) :
    2 * Fintype.card ι ≤ p.natDegree := by
  rw [hp,natDegree_mul ha hb,two_mul]
  exact Nat.add_le_add (grid_degree_lower ha hg hz) (grid_degree_lower hb hh hw)

def rootProduct (g : ι → K) := factors (fun i => (g i)⁻¹)

theorem rootProduct_unique (hg : Function.Injective g) (hn : ∀ i, g i ≠ 0)
    (hz : ∀ i, p.eval (g i) = 0) (hd : p.natDegree ≤ Fintype.card ι) :
    p = C (p.eval 0) * rootProduct g :=
  determined p (fun i => (g i)⁻¹) (fun _ _ h => hg (inv_injective h))
    (fun i => inv_ne_zero (hn i)) (by simpa only [inv_inv] using hz) hd

theorem split_interpolate (hp : p = a*b)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (hn : ∀ i, g i ≠ 0) (hm : ∀ i, h i ≠ 0)
    (hz : ∀ i, a.eval (g i) = 0) (hw : ∀ i, b.eval (h i) = 0)
    (hd : p.natDegree ≤ 2 * Fintype.card ι) :
    p = C (p.eval 0) * (rootProduct g * rootProduct h) := by
  by_cases ha : a = 0
  · simp [hp,ha]
  by_cases hb : b = 0
  · simp [hp,hb]
  have hl := grid_degree_lower ha hg hz
  have hr := grid_degree_lower hb hh hw
  rw [hp,natDegree_mul ha hb] at hd
  have ea := rootProduct_unique hg hn hz (by omega)
  have eb := rootProduct_unique hh hm hw (by omega)
  rw [hp,eval_mul,map_mul,mul_mul_mul_comm,← ea,← eb]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def signedGrid (s t : K) (e : ℕ) {lam : ℕ → ℕ} {r : ℕ}
    (a : Boxes lam r × Bool) : K :=
  (if a.2 then 1 else -1) * (t^a.1.1.val * (s⁻¹)^(a.1.2.val+e))

theorem signedGrid_injective {s q t : K} (p : Parameters q t) (hs : s^2 = q)
    (e : ℕ) (lam : ℕ → ℕ) (r : ℕ) :
    Function.Injective (signedGrid s t e (lam := lam) (r := r)) := by
  have hs0 : s ≠ 0 := by
    intro hs0
    exact p.q_ne (by simpa [hs0] using hs.symm)
  have ss (k l : ℕ) (u : Bool) :
      ((if u then 1 else -1) * (t^k * (s⁻¹)^(l+e)))^2 =
        t^(2*k) / q^(l+e) := by
    have hu : (if u then (1:K) else -1)^2 = 1 := by cases u <;> simp
    rw [mul_pow,hu,one_mul,mul_pow,← pow_mul, mul_comm k 2, ← pow_mul,
      mul_comm (l+e) 2,pow_mul s⁻¹ 2,inv_pow s 2,hs,inv_pow q,div_eq_mul_inv]
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ hab
  change (if a then 1 else -1) * (t^i.val * (s⁻¹)^(j.val+e)) =
    (if b then 1 else -1) * (t^k.val * (s⁻¹)^(l.val+e)) at hab
  have he := congrArg (fun x : K => x^2) hab
  dsimp only at he
  rw [ss,ss,div_eq_div_iff (pow_ne_zero _ p.q_ne) (pow_ne_zero _ p.q_ne),
    mul_comm (t^_),mul_comm (t^_)] at he
  obtain ⟨hc,hr⟩ := p.separate he
  have hi : i = k := Fin.ext (by omega)
  subst k
  have hj : j = l := Fin.ext (by omega)
  subst l
  have hsign := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ p.t_ne)
    (pow_ne_zero _ (inv_ne_zero hs0))) hab
  have hh : a = b := by
    cases a <;> cases b <;> first | rfl | norm_num at hsign
  rw [hh]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

theorem rank_bound_split {K : Type*} [Field K] {M : RatFunc K} {D p : Polynomial K}
    (hD : D ≠ 0)
    (hp : algebraMap (Polynomial K) (RatFunc K) p =
      algebraMap (Polynomial K) (RatFunc K) D * M) :
    ∃ B, D = M.denom * B ∧ p = M.num * B ∧ B ≠ 0 := by
  have hM : M = algebraMap (Polynomial K) (RatFunc K) p /
      algebraMap (Polynomial K) (RatFunc K) D := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hD), hp, mul_comm]
  have hden : M.denom ∣ D := (RatFunc.denom_dvd hD).2 ⟨p,hM⟩
  obtain ⟨B,hB⟩ := hden
  have hBne : B ≠ 0 := by
    intro hzero
    apply hD
    rw [hB,hzero,mul_zero]
  have hfrac : algebraMap (Polynomial K) (RatFunc K) p /
      algebraMap (Polynomial K) (RatFunc K) D =
    algebraMap (Polynomial K) (RatFunc K) M.num /
      algebraMap (Polynomial K) (RatFunc K) M.denom := by
    rw [← hM, RatFunc.num_div_denom]
  have hcross := (div_eq_div_iff
    (RatFunc.algebraMap_ne_zero hD)
    (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero M))).mp hfrac
  have hpoly : p * M.denom = M.num * (M.denom * B) := by
    apply RatFunc.algebraMap_injective
    simpa only [map_mul, ← hB] using hcross
  have heq : p * M.denom = (M.num * B) * M.denom := by
    calc
      p * M.denom = M.num * (M.denom * B) := hpoly
      _ = (M.num * B) * M.denom := by ring
  have hp' : p = M.num * B := mul_right_cancel₀ (RatFunc.denom_ne_zero M) heq
  exact ⟨B,hB,hp',hBne⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s q t : K} {M : RatFunc K} {δ : ℕ}

abbrev RankBoxes (i : ColShape) := Boxes i.row i.size × Bool

def zeroGrid (s t : K) (i : ColShape) (a : RankBoxes i) := signedGrid s t 0 a

def cancelGrid (s t : K) (δ : ℕ) (i : ColShape) (a : RankBoxes i) := t^δ * signedGrid s t 1 a

theorem zeroGrid_inj (p : Parameters q t) (hs : s^2 = q) (i : ColShape) :
    Function.Injective (zeroGrid s t i) := signedGrid_injective p hs 0 i.row i.size

theorem cancelGrid_inj (p : Parameters q t) (hs : s^2 = q) (δ : ℕ) (i : ColShape) :
    Function.Injective (cancelGrid s t δ i) := by
  intro a b he
  exact signedGrid_injective p hs 1 i.row i.size (mul_left_cancel₀ (pow_ne_zero _ p.t_ne) he)

omit [CharZero K] in
theorem signedGrid_ne (hs : s ≠ 0) (ht : t ≠ 0) (e : ℕ) (i : ColShape) (a : RankBoxes i) :
    signedGrid s t e a ≠ 0 :=
  mul_ne_zero (by split <;> simp) (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (inv_ne_zero hs)))

omit [CharZero K] in
theorem rank_grid_split {i : ColShape} {z : K} {P : K[X]}
    (h : RankZeros s t δ i M) (hz : z ≠ 0) (hm : M = RatFunc.C z * rankNeg K M)
    (hq : q ≠ 0) (ht : t ≠ 0) (hs : s^2 = q)
    (he : ∀ k, i.row (2*k) = i.row (2*k+δ))
    (hp : algebraMap K[X] (RatFunc K) P =
      algebraMap K[X] (RatFunc K) (rankDenPoly q t (q/t^δ) (diagramCells i.row i.size)) * M) :
    ∃ B : K[X], P = M.num * B ∧ B ≠ 0 ∧
      (∀ a, M.num.eval (zeroGrid s t i a) = 0) ∧ (∀ a, B.eval (cancelGrid s t δ i a) = 0) := by
  have hn : rankDenPoly q t (q/t^δ) (diagramCells i.row i.size) ≠ 0 := by
    intro hh
    have hc := rankDenPoly_const q t (q/t^δ) (diagramCells i.row i.size)
    rw [hh,map_zero] at hc
    exact zero_ne_one hc
  obtain ⟨B,hB,hp',hn'⟩ := rank_bound_split hn hp
  have ha (a : RankBoxes i) : a.1.2.val < i.row (2*a.1.1.val+δ) := by
    rw [← he]
    exact a.1.2.isLt
  refine ⟨B,hp',hn',fun a => (h.both hz hm _ _ a.2).2 (ha a),?_⟩
  intro a
  rw [cancelGrid,signedGrid,mul_left_comm,← mul_assoc (t^δ),← pow_add,add_comm δ]
  exact h.removed hz hm hq ht hs hB _ _ _ (ha a)

end
end BCMacdonald.Ward

/-! The grid lemma for both concrete moments. No condition on paired
parts is needed, including on the type B side with the fixed letter. -/
namespace BCMacdonald.Generic
open Ward
noncomputable section

theorem momentB_zeros (i : ColShape) : RankZeros sqrtQ t 1 i (momentB i) := by
  refine rank_target_zeros (q := q) (t := t) (b := boundaryB) (s := sqrtQ)
    parameters ground_independent sqrt_parameters.q_ne rfl boundaryB_ne
    (δ := 1) ?_ ?_ le_rfl 1 ?_ i
  · rfl
  · change (-1 : K) * (-sqrtQ) * t^1 = t*sqrtQ
    ring
  · intro e he
    exact lineShifts_B (q := q) (t := t) sqrt_parameters.q_ne rfl parameters.t_ne
      (trans_units (ground_independent.transcendental 1)) he

theorem momentC_zeros (i : ColShape) : RankZeros sqrtQ t 0 i (momentC i) := by
  refine rank_target_zeros (q := q) (t := t) (b := boundaryC) (s := sqrtQ)
    parameters ground_independent sqrt_parameters.q_ne rfl boundaryC_ne
    (δ := 0) ?_ ?_ (Nat.zero_le _) 0 ?_ i
  · change sqrtT * (sqrtQ*sqrtT) = sqrtT^2*sqrtQ
    ring
  · change (-sqrtT) * (-(sqrtQ*sqrtT)) * t^0 = sqrtT^2*sqrtQ
    ring
  · intro e he
    exact lineShifts_C (q := q) (t := t) sqrt_parameters.q_ne rfl
      sqrt_parameters.t_ne rfl he

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward

theorem shape_count_split (i : ColShape) :
    i.size = topCount i.row i.size + bottomCount i.row i.size := by
  rw [← count_split]
  exact (colRow_sum i.mult (2*i.size) (show i.size ≤ 2*i.size by omega)).symm

theorem unpaired_more (i : ColShape) (hu : ¬ Paired i.row) :
    i.size < 2 * Fintype.card (Boxes i.row i.size) := by
  have hn := mt (count_eq_iff_paired (r := i.size) i.row_antitone
    (fun j hj => i.padding j (by omega))).mp hu
  have hs := shape_count_split i
  have hl := count_le i.row i.size i.row_antitone
  rw [card_boxes]
  omega

end BCMacdonald.Ward

/-! Interpolate the cleared rank polynomials. For an unpaired C shape
the two separate degree lower bounds already exceed the total budget. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

theorem rankBoxes_card (i : ColShape) : Fintype.card (RankBoxes i) =
    2 * Fintype.card (Boxes i.row i.size) := by
  change Fintype.card (Boxes i.row i.size × Bool) = _
  rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

theorem rankBoxes_paired {i : ColShape} (hi : Paired i.row) :
    Fintype.card (RankBoxes i) = i.size := by
  have he := (count_eq_iff_paired (r := i.size) i.row_antitone
    (fun j hj => i.padding j (by omega))).mpr hi
  rw [rankBoxes_card,card_boxes, two_mul]
  have hc := shape_count_split i
  omega

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward Polynomial
noncomputable section

theorem momentC_unpaired (i : ColShape) (hu : ¬ Paired i.row) : momentC i = 0 := by
  by_contra hn
  obtain ⟨P,hd,hp⟩ := momentC_bounded i
  have hm : momentC i = RatFunc.C 1 * rankNeg K (momentC i) := by
    rw [map_one,one_mul]; exact (momentC_parity i).1
  have he : q / t^0 = q := by simp
  obtain ⟨B,hB,hne,hg,hh⟩ := rank_grid_split (q := q) (t := t) (s := sqrtQ)
    (P := P) (momentC_zeros i) one_ne_zero hm parameters.q_ne parameters.t_ne rfl
    (fun _ => rfl) (by rwa [he])
  have hl := split_degree hB (RatFunc.num_ne_zero hn) hne
    (zeroGrid_inj parameters (s := sqrtQ) rfl i)
    (cancelGrid_inj parameters (s := sqrtQ) rfl 0 i) hg hh
  rw [rankBoxes_card] at hl
  have hs := unpaired_more i hu
  omega

def ClearedRank (δ : ℕ) (i : ColShape) (M : RatFunc K) : Prop :=
  ∃ P : K[X],
    algebraMap K[X] (RatFunc K) P =
      algebraMap K[X] (RatFunc K) (rankDenPoly q t (q/t^δ) (diagramCells i.row i.size)) * M ∧
    P = C (P.eval 0) * (rootProduct (zeroGrid sqrtQ t i) *
      rootProduct (cancelGrid sqrtQ t δ i))

theorem ClearedRank_of_grid {δ : ℕ} {i : ColShape} (hi : Paired i.row)
    (he : ∀ k, i.row (2*k) = i.row (2*k+δ))
    {M : RatFunc K} {z : K} (hz : z ≠ 0) (hm : M = RatFunc.C z * rankNeg K M)
    (hb : BoundedMoment (q/t^δ) i M) (h : RankZeros sqrtQ t δ i M) :
    ClearedRank δ i M := by
  obtain ⟨P,hd,hp⟩ := hb
  obtain ⟨B,hB,_,hg,hh⟩ := rank_grid_split (q := q) h hz hm parameters.q_ne
    parameters.t_ne rfl he hp
  refine ⟨P,hp,split_interpolate hB (zeroGrid_inj parameters (s := sqrtQ) rfl i)
    (cancelGrid_inj parameters (s := sqrtQ) rfl δ i)
    (signedGrid_ne sqrt_parameters.q_ne parameters.t_ne 0 i)
    (fun a => mul_ne_zero (pow_ne_zero _ parameters.t_ne)
      (signedGrid_ne sqrt_parameters.q_ne parameters.t_ne 1 i a)) hg hh ?_⟩
  rwa [rankBoxes_paired hi]

theorem momentC_cleared {i : ColShape} (hi : Paired i.row) : ClearedRank 0 i (momentC i) := by
  refine ClearedRank_of_grid hi (fun _ => rfl) (one_ne_zero : (1:K) ≠ 0) ?_ ?_ (momentC_zeros i)
  · rw [map_one,one_mul]; exact (momentC_parity i).1
  · simpa only [pow_zero,div_one] using momentC_bounded i

theorem momentB_cleared {i : ColShape} (hi : Paired i.row) : ClearedRank 1 i (momentB i) := by
  refine ClearedRank_of_grid hi hi (pow_ne_zero i.size (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
    ?_ ?_ (momentB_zeros i)
  · rw [map_pow,map_neg,map_one]; exact momentB_parity i
  · simpa only [pow_one] using momentB_bounded i

end
end BCMacdonald.Generic

/-! Explicit product for the cleared rational moment up to its actual
value at rank zero. Computing those initial values remains a separate input. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

theorem rank_initial {M : RatFunc F} {P D : F[X]} (h0 : D.eval 0 = 1)
    (hp : algebraMap F[X] (RatFunc F) P = algebraMap F[X] (RatFunc F) D * M) :
    M.denom.eval 0 ≠ 0 ∧ RatFunc.eval (RingHom.id F) 0 M = P.eval 0 := by
  have hn : D ≠ 0 := by intro h; rw [h,eval_zero] at h0; exact zero_ne_one h0
  obtain ⟨B,hB,he,_⟩ := rank_bound_split hn hp
  rw [hB,eval_mul] at h0
  have hd : M.denom.eval 0 ≠ 0 := left_ne_zero_of_mul_eq_one h0
  refine ⟨hd,?_⟩
  change M.num.eval 0 / M.denom.eval 0 = _
  rw [div_eq_iff hd,he,eval_mul,mul_assoc,mul_comm (B.eval 0),h0,mul_one]

theorem rankDenPoly_zero (q t z : F) (S : Finset (ℕ × ℕ)) :
    (rankDenPoly q t z S).eval 0 = 1 := by simp [rankDenPoly,eval_prod]

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward Polynomial
noncomputable section

def rankProfile (δ : ℕ) (i : ColShape) : K[X] :=
  rootProduct (zeroGrid sqrtQ t i) * rootProduct (cancelGrid sqrtQ t δ i)

theorem ClearedRank.product {δ : ℕ} {i : ColShape} {M : RatFunc K} (hm : ClearedRank δ i M) :
    M.denom.eval 0 ≠ 0 ∧
    algebraMap K[X] (RatFunc K) (rankDenPoly q t (q/t^δ) (diagramCells i.row i.size)) * M =
      RatFunc.C (RatFunc.eval (RingHom.id K) 0 M) *
        algebraMap K[X] (RatFunc K) (rankProfile δ i) := by
  obtain ⟨P,hP,hf⟩ := hm
  obtain ⟨hd,h0⟩ := rank_initial (rankDenPoly_zero _ _ _ _) hP
  refine ⟨hd,?_⟩
  rw [h0,← hP,← RatFunc.algebraMap_C,← map_mul]
  exact congrArg _ hf

theorem momentC_product (i : ColShape) :
    (momentC i).denom.eval 0 ≠ 0 ∧
    algebraMap K[X] (RatFunc K) (rankDenPoly q t q (diagramCells i.row i.size)) * momentC i =
      RatFunc.C (RatFunc.eval (RingHom.id K) 0 (momentC i)) *
        algebraMap K[X] (RatFunc K) (rankProfile 0 i) := by
  by_cases hi : Paired i.row
  · simpa only [pow_zero,div_one] using (momentC_cleared hi).product
  · simp [momentC_unpaired i hi]

theorem momentB_product {i : ColShape} (hi : Paired i.row) :
    (momentB i).denom.eval 0 ≠ 0 ∧
    algebraMap K[X] (RatFunc K) (rankDenPoly q t (q/t) (diagramCells i.row i.size)) * momentB i =
      RatFunc.C (RatFunc.eval (RingHom.id K) 0 (momentB i)) *
        algebraMap K[X] (RatFunc K) (rankProfile 1 i) := by
  simpa only [pow_one] using (momentB_cleared hi).product

end
end BCMacdonald.Generic
