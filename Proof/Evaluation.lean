import Proof.Gaussian
import Proof.Interpolation

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t : F}

def forwardBox (k : ℕ) (x : ℕ × ℕ) : ℤ × ℤ := ((x.2:ℤ)+1,(k:ℤ)-x.1)

theorem forwardBox_inj (k : ℕ) : Function.Injective (forwardBox k) := by
  intro x y he
  simp only [forwardBox, Prod.mk.injEq] at he
  exact Prod.ext (by omega) (by omega)

theorem boxEigen_forward (h : AlgebraicIndependent ℚ ![q,t]) (k : ℕ)
    (i : ColShape) (hi : i ≠ 0) :
    boxEigen q t (q*t^k) i.row i.size ≠ 0 := by
  have hq : q ≠ 0 := h.ne_zero 0
  have ht : t ≠ 0 := h.ne_zero 1
  have hm (x : ℕ × ℕ) : boxMon q t (forwardBox k x) =
      q*t^k * (q^x.2 * (t⁻¹)^x.1) := by
    simp only [boxMon,forwardBox,zpow_sub₀ ht,zpow_add₀ hq,zpow_natCast,zpow_one,
      inv_pow,div_eq_mul_inv]
    ring
  let S := diagramCells i.row i.size
  have he : S.image boxPlus ≠ S.image (forwardBox k) := by
    intro he
    have hx : boxPlus (0,0) ∈ S.image (forwardBox k) := he ▸ mem_image_of_mem boxPlus (i.origin hi)
    obtain ⟨y,_,hy⟩ := mem_image.mp hx
    simp only [boxPlus,forwardBox,Prod.mk.injEq] at hy
    omega
  rw [ne_eq,← sum_support_eq (boxMon_independent h),sum_image boxPlus_inj.injOn,
    sum_image (forwardBox_inj k).injOn] at he
  rw [boxEigen_sum]
  apply mul_ne_zero (boxFactor_ne hq (trans_ne_one (h.transcendental 0))
    (trans_ne_one (h.transcendental 1)))
  apply sub_ne_zero.mpr
  simpa only [ne_eq, hm, boxMon_plus, mul_sum] using he

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {i : ColShape}

def pairedCell (a : RankBoxes i) : ℕ × ℕ :=
  (2*a.1.1.val + (if a.2 then 1 else 0), a.1.2.val)

theorem pairedCell_inj (i : ColShape) : Function.Injective (pairedCell (i := i)) := by
  rintro ⟨⟨a,b⟩,s⟩ ⟨⟨c,d⟩,u⟩ he
  simp only [pairedCell,Prod.mk.injEq] at he
  have ha : a=c := Fin.ext (by split_ifs at he <;> omega)
  subst c
  have hb : b=d := Fin.ext he.2
  subst d
  cases s <;> cases u <;> simp_all

theorem pairedCell_image (hi : Paired i.row) :
    univ.image (pairedCell (i := i)) = diagramCells i.row i.size := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨⟨a,b⟩,s⟩,_,rfl⟩ := mem_image.mp hx
    simp only [pairedCell,mem_diagramCells]
    have hb : b.val < i.row (2*a.val+(if s then 1 else 0)) := by
      cases s
      · exact b.isLt
      · simpa only [hi a.val] using b.isLt
    refine ⟨?_,hb⟩
    by_contra! h
    rw [i.padding _ h] at hb
    omega
  · rw [card_image_of_injective _ (pairedCell_inj i), card_univ, rankBoxes_paired hi, ColShape.card]

theorem pairedCell_prod {M : Type*} [CommMonoid M] (hi : Paired i.row) (f : ℕ × ℕ → M) :
    (∏ x ∈ diagramCells i.row i.size, f x) =
      ∏ a : Boxes i.row i.size, f (2*a.1.val,a.2.val)*f (2*a.1.val+1,a.2.val) := by
  rw [← pairedCell_image hi, prod_image (pairedCell_inj i).injOn]
  change (∏ a : Boxes i.row i.size × Bool, f (pairedCell a)) = _
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

def halfProduct (q t z : F) (i : ColShape) : F[X] :=
  ∏ a : Boxes i.row i.size, (1-X^2 * C (z * (q^a.2.val*(t⁻¹)^(2*a.1.val))))

theorem halfProduct_zero (q t z : F) (i : ColShape) : (halfProduct q t z i).eval 0 = 1 := by
  simp [halfProduct,eval_prod]

theorem halfProduct_ne (q t z : F) (i : ColShape) : halfProduct q t z i ≠ 0 := by
  intro he
  have H := halfProduct_zero q t z i
  rw [he,eval_zero] at H
  exact zero_ne_one H

theorem rankDenPoly_half (q t z : F) {i : ColShape} (hi : Paired i.row) :
    rankDenPoly q t z (diagramCells i.row i.size) =
      halfProduct q t z i * halfProduct q t (z/t) i := by
  rw [rankDenPoly, pairedCell_prod hi, Finset.prod_mul_distrib]
  unfold halfProduct
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  simp only [boxWeight,pow_succ,div_eq_mul_inv]
  ring_nf

theorem signedGrid_product (s q t : F) (hs : s^2=q) (δ e : ℕ) (i : ColShape) :
    rootProduct (fun a : RankBoxes i => t^δ * signedGrid s t e a) =
      halfProduct q t (q^e*(t⁻¹)^(2*δ)) i := by
  rw [rootProduct, factors, halfProduct]
  change (∏ a : Boxes i.row i.size × Bool, (1-C ((t^δ * signedGrid s t e a)⁻¹)*X)) = _
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_bool]
  let w := (t^δ * (t^a.1.val * (s⁻¹)^(a.2.val+e)))⁻¹
  have hw : q^e*(t⁻¹)^(2*δ) * (q^a.2.val*(t⁻¹)^(2*a.1.val)) = w^2 := by
    simp only [w, ← hs, mul_inv_rev, ← inv_pow, inv_inv, mul_pow]
    simp only [inv_pow, pow_add, ← pow_mul, Nat.mul_comm _ 2]
    ring
  rw [hw]
  simp only [signedGrid, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul,
    mul_neg, inv_neg, map_neg, map_pow]
  unfold w
  ring

theorem cancelGrid_product (s q t : F) (hs : s^2=q) (δ : ℕ) (i : ColShape) :
    rootProduct (cancelGrid s t δ i) = halfProduct q t (q*(t⁻¹)^(2*δ)) i := by
  simpa only [cancelGrid, pow_one] using signedGrid_product s q t hs δ 1 i

theorem zeroGrid_product (s q t : F) (hs : s^2=q) (i : ColShape) :
    rootProduct (zeroGrid s t i) = halfProduct q t 1 i := by
  simpa only [zeroGrid, pow_zero,one_mul,mul_zero] using signedGrid_product s q t hs 0 0 i

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem sum_interleaved (c : ℕ → F) (n : ℕ) :
    ∑ i ∈ range (2*n), c i = ∑ i ∈ range n, (c (2*i) + c (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem even_newton (q t : F) (x c d : ℕ → F)
    (h0 : c 0 = 1) (hn : ∀ n : ℕ, (n:F)*c n = ∑ i ∈ range n, d (n-i)*c i)
    (ho : ∀ j, d (2*j+1) = 0)
    (he : ∀ j : ℕ, 0 < j → d (2*j) = 2 * (Shifts.scale t q j * x (j-1)))
    (n : ℕ) : c (2*n) = dualRow q t x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, h0, dualRow_base]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := F) |>.mpr (show 2*n ≠ 0 by omega))
    rw [hn, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (2:F), dualRow_newton,
      sum_interleaved, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show 2*n-(2*i+1) = 2*(n-i-1)+1 by omega, ho, zero_mul, add_zero,
      show 2*n-2*i=2*(n-i) by omega, he _ (by omega), ih i h]
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

/-- Specializing the rank alone does not require independence of Ω. -/
def RankAdmissible (q t U : F) (b : Fin 4 → F) : Prop :=
  ∀ i : ColShape, (rankDenPoly q t ((∏ j, b j)/t^2) (diagramCells i.row i.size)).eval U ≠ 0

def rankValue (U : F) := SpecAt (algebraMap (Polynomial F) (RatFunc F)) (evalRingHom U)

variable {q t s U : F} {b : Fin 4 → F}

theorem rankValue_eval {M : RatFunc F} {a : F} (h : rankValue U M a) :
    M.denom.eval U ≠ 0 ∧ RatFunc.eval (RingHom.id F) U M = a := by
  obtain ⟨p,d,hd,he,hv⟩ := h
  change d.eval U ≠ 0 at hd
  change a*d.eval U = p.eval U at hv
  have hn : d ≠ 0 := by intro e; exact hd (by rw [e,eval_zero])
  obtain ⟨B,hB,hp,_⟩ := rank_bound_split hn ((mul_comm _ _).trans he).symm
  rw [hB,eval_mul] at hd
  have hh := left_ne_zero_of_mul hd
  refine ⟨hh,?_⟩
  change M.num.eval U / M.denom.eval U = _
  rw [div_eq_iff hh]
  rw [hB,hp,eval_mul,eval_mul,← mul_assoc] at hv
  exact mul_right_cancel₀ (right_ne_zero_of_mul hd) hv.symm

theorem rankValue_const (U a : F) : rankValue U (RatFunc.C a) a := by
  simpa only [RatFunc.algebraMap_C,coe_evalRingHom,eval_C] using
    specAt_map (algebraMap (Polynomial F) (RatFunc F)) (evalRingHom U) (C a)

theorem rankValue_X (U : F) : rankValue U RatFunc.X U := by
  simpa only [RatFunc.algebraMap_X,coe_evalRingHom,eval_X] using
    specAt_map (algebraMap (Polynomial F) (RatFunc F)) (evalRingHom U) X

theorem rankAdmissible_zero (q t : F) (b : Fin 4 → F) :
    RankAdmissible q t 0 b := by
  intro i
  rw [rankDenPoly_zero]
  exact one_ne_zero

variable [CharZero F]

theorem RankAdmissible.exists_value (hU : RankAdmissible q t U b)
    (hs : s^2=q) (ha : AlgebraicIndependent ℚ ![q,t]) (hb : ∀ i, b i ≠ 0)
    (i : ColShape) : ∃ v, rankValue U
      (rowsAt (rank_hasRows hs ha hb) (MvPolynomial.map RatFunc.C (monicP ha i))) v := by
  obtain ⟨p,hp⟩ := rank_box_certificate hs ha hb i 0
  rw [translateP_zero,rank_tupleOmega,← rankDenPoly_apply] at hp
  let d := rankDenPoly q t ((∏ j, b j)/t^2) (diagramCells i.row i.size)
  exact ⟨p.eval U/d.eval U,p,d,hU i,(mul_comm _ _).trans hp.symm,div_mul_cancel₀ _ (hU i)⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t s U : F} {b : Fin 4 → F}

/-- First specialize monic basis coordinates. Every row then specializes
by the same ring map. This constructs a solution without any target
diagonal or target uniqueness hypothesis. -/
theorem RankAdmissible.specialize (hU : RankAdmissible q t U b)
    (hs : s^2=q) (ha : AlgebraicIndependent ℚ ![q,t]) (hb : ∀ i, b i ≠ 0) :
    ∃ M, tupleSolution q t U b M ∧ ∀ g,
      rankValue U (rowsAt (rank_hasRows hs ha hb) (MvPolynomial.map RatFunc.C g)) (M g) := by
  let L := rowsAt (rank_hasRows hs ha hb)
  let j := algebraMap (Polynomial F) (RatFunc F)
  let v := Polynomial.evalRingHom U
  have hj : Function.Injective j := IsFractionRing.injective _ _
  choose a he using hU.exists_value hs ha hb
  let M := (monicP ha).constr F a
  have hB (i : ColShape) : SpecAt j v
      (L (MvPolynomial.map RatFunc.C (monicP ha i)))
      (M (MvPolynomial.map (RingHom.id F) (monicP ha i))) := by
    rw [MvPolynomial.map_id]
    unfold M
    rw [Module.Basis.constr_basis]
    exact he i
  have hw := specAt_ground RatFunc.C (RingHom.id F) j v (rankValue_const U)
    (monicP ha) (L := L) (M := M) hB
  have hL : tupleSolution _ _ _ _ L := rowsAt_spec (rank_hasRows hs ha hb)
  refine ⟨M,⟨?_,?_⟩,fun g => by simpa only [MvPolynomial.map_id] using hw g⟩
  · have H := hw 1
    rw [map_one (MvPolynomial.map RatFunc.C),map_one (MvPolynomial.map (RingHom.id F)),hL.1] at H
    exact H.unique hj (specAt_one _ _)
  · intro r hr g
    have H := polynomialRow_together RatFunc.C (RingHom.id F) (q := q) (t := t)
      (D := SpecAt j v) (ha.ne_zero 1) (trans_ne_one (ha.transcendental 1))
      (rankValue_X U) (rankValue_const U (b 0)) (rankValue_const U (b 1))
      (rankValue_const U (b 2)) (rankValue_const U (b 3)) r g
    have H' := H.spec hw
    have hz := hL.2 r hr (MvPolynomial.map RatFunc.C g)
    simp only [rankLetters,Function.comp_apply] at hz
    rw [hz,MvPolynomial.map_id] at H'
    exact H'.unique hj (specAt_zero _ _)

theorem RankAdmissible.moments (hU : RankAdmissible q t U b)
    (hs : s^2=q) (ha : AlgebraicIndependent ℚ ![q,t]) (hb : ∀ i, b i ≠ 0) :
    ∃ M, tupleSolution q t U b M ∧ ∀ x i,
      (rankMoment hs ha hb x i).denom.eval U ≠ 0 ∧
      RatFunc.eval (RingHom.id F) U (rankMoment hs ha hb x i) =
        M (translateP x (monicP ha i)) := by
  obtain ⟨M,hm,hw⟩ := hU.specialize hs ha hb
  exact ⟨M,hm,fun x i => rankValue_eval (hw _)⟩

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t s : F} {b : Fin 4 → F}

theorem rankMoment_initial (hs : s^2=q) (ha : AlgebraicIndependent ℚ ![q,t])
    (hb : ∀ i, b i ≠ 0) {J : MvPolynomial ℕ F →ₗ[F] F}
    (hJ : tupleSolution q t 0 b J) (x : ℕ → F) (i : ColShape) :
    RatFunc.eval (RingHom.id F) 0 (rankMoment hs ha hb x i) =
      J (translateP x (monicP ha i)) := by
  obtain ⟨M,hm,hw⟩ := (rankAdmissible_zero q t b).moments hs ha hb
  rw [(hw x i).2, initial_unique ha hm hJ]

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward
noncomputable section

theorem momentB_initial (i : ColShape) :
    RatFunc.eval (RingHom.id K) 0 (momentB i) =
      initialJ q t 1 (translateP 1 (groundP i)) :=
  rankMoment_initial (s := sqrtQ) (q := q) (t := t) (b := boundaryB)
    rfl ground_independent boundaryB_ne
    (initialJ_B rfl parameters.t_ne (Kernel.units_right parameters)) 1 i

theorem momentC_initial (i : ColShape) :
    RatFunc.eval (RingHom.id K) 0 (momentC i) =
      initialJ q t 0 (groundP i) := by
  have H := rankMoment_initial (s := sqrtQ) (q := q) (t := t) (b := boundaryC)
    rfl ground_independent boundaryC_ne
    (initialJ_C (u := sqrtT) (v := sqrtQ*sqrtT) rfl (mul_pow _ _ 2)
      parameters.t_ne (Kernel.units_right parameters)) 0 i
  rw [translateP_zero] at H
  exact H

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def affineArg (δ : F) (z : ℕ → F) := (translateP (fun _ => δ)).comp (pairArg z)

theorem affineArg_X (δ : F) (z : ℕ → F) (j : ℕ) :
    affineArg δ z (X j) = C (z j) * (X j + C δ) := by
  simp [affineArg, translateP, pairArg]

theorem affineArg_C (δ : F) (z : ℕ → F) (c : F) :
    affineArg δ z (C c) = C c := by simp [affineArg, translateP, pairArg]

theorem pderiv_affineArg (δ : F) (z : ℕ → F) (j : ℕ) (f : MvPolynomial ℕ F) :
    pderiv j (affineArg δ z f) = C (z j) * affineArg δ z (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [affineArg_C, pderiv_C, map_zero, mul_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f i hf =>
    rw [map_mul, pderiv_mul, hf, affineArg_X, pderiv_C_mul, map_add, pderiv_C,
      pderiv_mul, map_add, map_mul, map_mul, affineArg_X]
    by_cases h : i = j
    · rw [h, pderiv_X_self, map_one]
      ring
    · rw [pderiv_X_of_ne h, map_zero]
      ring

def affineJ (q t δ : F) (z : ℕ → F) :=
  (initialJ q t δ).comp (affineArg δ z).toLinearMap

theorem affineJ_one (q t δ : F) (z : ℕ → F) : affineJ q t δ z 1 = 1 := by
  change initialJ q t δ (affineArg δ z 1) = 1
  rw [map_one]
  exact gaussian_one _ _

theorem affineJ_step (q t δ : F) (z : ℕ → F) (i : ℕ) (f : MvPolynomial ℕ F) :
    affineJ q t δ z (X i*f) =
      (z i * (gaussMean q t δ i + δ)) * affineJ q t δ z f +
      (z i ^ 2 * gaussVar q t i) * affineJ q t δ z (pderiv i f) := by
  simp only [affineJ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, initialJ]
  rw [map_mul, affineArg_X, mul_assoc, initial_linear, add_mul, map_add, gaussian_X,
    pderiv_affineArg, initial_linear, initial_linear]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def affineLog (q t δ : F) (z : ℕ → F) (n : ℕ) :=
  (1-t^n)*(z (n-1)*(gaussMean q t δ (n-1)+δ)) +
    doubled (fun j => (1-t^j)*((z (j-1)^2 * gaussVar q t (j-1))*((1-t^j)/(j:F)))) n

omit [CharZero F] in
theorem affineLog_odd (q t δ : F) (z : ℕ → F) (j : ℕ) :
    affineLog q t δ z (2*j+1) = 0 := by
  simp [affineLog, gaussMean, doubled]

theorem affineLog_even {q t : F} (hq : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    (δ : F) (y : ℕ → F) (j : ℕ) (hj : 0 < j) :
    affineLog q t δ (y*kernelScale q) (2*j) =
      Shifts.scale t q j * ((y (j-1))^2 + (2*δ-1)*y (2*j-1)) := by
  have H := (initialJ_law q δ ht).scale (j-1)
  rw [Nat.sub_add_cancel hj] at H
  have hj' : 1 ≤ 2*j := by omega
  rw [affineLog, gaussMean, Nat.sub_add_cancel hj']
  simp only [doubled, show 2*j%2 = 0 by omega, if_true, show 2*j/2 = j by omega,
    Pi.mul_apply, kernelScale, Nat.sub_add_cancel hj, Nat.sub_add_cancel hj']
  rw [mul_assoc (_ ^ 2) (gaussVar _ _ _), H, Shifts.scale]
  have hq' := hq (2*j) hj'
  have ht' := ht (2*j) hj'
  have hu := hq j hj
  field_simp
  rw [pow_mul' q 2 j]
  ring

theorem affineJ_kernel (q t δ : F) (y : ℕ → F) (n : ℕ) :
    affineJ q t δ (y*kernelScale q) (vertexA t n) =
      initialJ q t δ (translateP (fun _ => δ) (pairArg y (kernelBase q t n))) := by
  change initialJ q t δ (translateP _ (pairArg _ _)) = _
  congr 2
  apply MvPolynomial.funext
  intro x
  rw [kernelBase, eval_pairArg, eval_pairArg, eval_pairArg, mul_assoc]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Symmetric MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- The coefficient of the two quadratic kernels, represented by
their symmetric and exterior square power sums. -/
def squareAlphabet (δ : F) (y : ℕ → F) (i : ℕ) :=
  ((y i)^2 + (2*δ-1)*y (2*i+1))/2

theorem initialJ_kernel {q t : F} (hq : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    (δ : F) (y : ℕ → F) (n : ℕ) :
    initialJ q t δ (translateP (fun _ => δ) (pairArg y (kernelBase q t (2*n)))) =
      dualRow q t (squareAlphabet δ y) n := by
  rw [← affineJ_kernel]
  let z := y * kernelScale q
  refine even_newton q t _ (fun j => affineJ q t δ z (vertexA t j))
    (affineLog q t δ z) (by simp only [vertexA_zero, affineJ_one]) ?_
    (affineLog_odd q t δ z) ?_ n
  · intro j
    exact gaussian_newton t _ _ _ (affineJ_step q t δ z) j
  · intro j hj
    unfold z
    rw [affineLog_even hq ht δ y j hj, squareAlphabet, show 2*(j-1)+1 = 2*j-1 by omega]
    ring

def initialCoeff (q t δ : F) (P : Module.Basis ColShape F (MvPolynomial ℕ F)) (i : ColShape) :=
  cauchyNorm q t P i * initialJ q t δ (translateP (fun _ => δ) (P i))

theorem square_expansion {q t : F} (hq : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    {P : Module.Basis ColShape F (MvPolynomial ℕ F)} (hp : CauchyDual q t P)
    (δ : F) (y : ℕ → F) (n : ℕ) :
    dualRow q t (squareAlphabet δ y) n =
      ∑ i ∈ colShapesAt (2*n), initialCoeff q t δ P i * eval y (P i) := by
  have he : pairArg y (kernelBase q t (2*n)) =
      ∑ i ∈ colShapesAt (2*n), (cauchyNorm q t P i * eval y (P i)) • P i := by
    apply MvPolynomial.funext
    intro x
    rw [eval_pairArg, eval_kernelBase, hp.2, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, map_mul, eval_C]
    ring
  rw [← initialJ_kernel hq ht, he, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, initialCoeff]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel Alphabet MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

variable {q t : F} {P : Module.Basis ColShape F (MvPolynomial ℕ F)}

theorem square_strict (U : List F) :
    squareAlphabet 0 (sums U) = sums (strictPairs U) := by
  funext i
  rw [squareAlphabet, div_eq_iff (by norm_num : (2:F) ≠ 0), mul_comm _ (2:F), strict_power]
  ring

theorem square_weak (U : List F) :
    squareAlphabet 1 (sums U) = sums (weakPairs U) := by
  funext i
  rw [squareAlphabet, div_eq_iff (by norm_num : (2:F) ≠ 0), mul_comm _ (2:F), weak_power]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward
noncomputable section

def cMinus := initialCoeff q t 0 groundP
def cPlus := initialCoeff q t 1 groundP

theorem cMinus_initial (i : ColShape) : cMinus i =
    cauchyNorm q t groundP i * RatFunc.eval (RingHom.id K) 0 (momentC i) := by
  rw [momentC_initial, cMinus, initialCoeff, show (fun _ : ℕ => (0:K)) = 0 from rfl, translateP_zero]

theorem cPlus_initial (i : ColShape) : cPlus i =
    cauchyNorm q t groundP i * RatFunc.eval (RingHom.id K) 0 (momentB i) := by
  rw [momentB_initial]
  rfl

theorem cMinus_unpaired (i : ColShape) (hu : ¬ Paired i.row) : cMinus i = 0 := by
  rw [cMinus_initial, momentC_unpaired i hu]
  simp

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward Polynomial
noncomputable section

def commonDen (i : ColShape) := halfProduct q t (q/t) i
def commonNum (i : ColShape) := halfProduct q t 1 i

theorem commonDen_ne (i : ColShape) :
    algebraMap K[X] (RatFunc K) (commonDen i) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (halfProduct_ne _ _ _ _)

theorem momentC_common (i : ColShape) :
    algebraMap K[X] (RatFunc K) (commonDen i) * momentC i =
      RatFunc.C (RatFunc.eval (RingHom.id K) 0 (momentC i)) *
        algebraMap K[X] (RatFunc K) (commonNum i) := by
  by_cases hi : Paired i.row
  · have H := (momentC_product i).2
    rw [rankDenPoly_half q t q hi, rankProfile, zeroGrid_product sqrtQ q t rfl,
      cancelGrid_product sqrtQ q t rfl, mul_zero, pow_zero, mul_one, map_mul, map_mul] at H
    apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero (halfProduct_ne q t q i))
    unfold commonDen commonNum
    rw [← mul_assoc, H]
    ac_rfl
  · simp [momentC_unpaired i hi]

theorem momentB_common {i : ColShape} (hi : Paired i.row) :
    algebraMap K[X] (RatFunc K) (commonDen i) * momentB i =
      RatFunc.C (RatFunc.eval (RingHom.id K) 0 (momentB i)) *
        algebraMap K[X] (RatFunc K) (commonNum i) := by
  have H := (momentB_product hi).2
  rw [rankDenPoly_half q t (q/t) hi, rankProfile, zeroGrid_product sqrtQ q t rfl,
    cancelGrid_product sqrtQ q t rfl, mul_one,
    show q*(t⁻¹)^2=q/t/t by rw [div_eq_mul_inv,div_eq_mul_inv]; ring,
    map_mul, map_mul, mul_comm (algebraMap K[X] (RatFunc K) (halfProduct q t (q/t) i))] at H
  apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero (halfProduct_ne q t (q/t/t) i))
  unfold commonDen commonNum
  rw [← mul_assoc, H]
  rw [mul_left_comm _ (RatFunc.C _), mul_comm (algebraMap K[X] (RatFunc K) (halfProduct q t 1 i))]

theorem moment_exchange (i : ColShape) :
    RatFunc.C (cMinus i) * momentB i = RatFunc.C (cPlus i) * momentC i := by
  by_cases hi : Paired i.row
  · apply mul_left_cancel₀ (commonDen_ne i)
    rw [mul_left_comm, momentB_common hi, mul_left_comm _ (RatFunc.C (cPlus i)),
      momentC_common, cMinus_initial, cPlus_initial, map_mul, map_mul]
    ac_rfl
  · rw [cMinus_unpaired i hi, momentC_unpaired i hi, map_zero,zero_mul,mul_zero]

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {F : Type*} [Field F]

theorem rankAdmissible_power {q t : F} (h : Parameters q t) {b : Fin 4 → F}
    (δ n : ℕ) (hz : (∏ j, b j)/t^2 = q/t^δ) :
    RankAdmissible q t (t^n) b := by
  intro i
  rw [rankDenPoly, hz, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro ij _
  rw [eval_sub,eval_one,eval_mul,eval_pow,eval_X,eval_C,boxWeight]
  intro he
  have H := (sub_eq_zero.mp he).symm
  have hpow : q^(ij.2+1)*t^(n*2) = q^0*t^(δ+ij.1) := by
    rw [pow_zero, one_mul, pow_succ, pow_mul, pow_add]
    simp only [inv_pow] at H
    field_simp [h.t_ne] at H
    linear_combination H
  have := (h.separate hpow).1
  omega

end
end BCMacdonald.Ward

namespace BCMacdonald.Generic
open Ward
noncomputable section

theorem admissible_B (n : ℕ) : RankAdmissible q t (t^n) boundaryB := by
  apply rankAdmissible_power parameters 1 n
  rw [boundaryB_prod]
  field_simp [parameters.t_ne]

theorem admissible_C (n : ℕ) : RankAdmissible q t (t^n) boundaryC := by
  apply rankAdmissible_power parameters 0 n
  rw [boundaryC_prod]
  field_simp [parameters.t_ne]

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Ward MvPolynomial Finset Symmetric
noncomputable section

def strictPoly (b : ℕ) :=
  ∑ i ∈ colShapesAt (2*b), cMinus i • translateP 1 (groundP i)

def weakPoly (b : ℕ) := ∑ i ∈ colShapesAt (2*b), cPlus i • groundP i

theorem eval_strictPoly (b : ℕ) (x : ℕ → K) :
    eval x (strictPoly b) = dualRow q t (squareAlphabet 0 (x+1)) b := by
  rw [strictPoly, map_sum, square_expansion (Kernel.units_left parameters)
    (Kernel.units_right parameters) groundP_cauchy]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul,map_mul,eval_C,eval_translateP]
  rfl

theorem eval_weakPoly (b : ℕ) (x : ℕ → K) :
    eval x (weakPoly b) = dualRow q t (squareAlphabet 1 x) b := by
  rw [weakPoly, map_sum, square_expansion (Kernel.units_left parameters)
    (Kernel.units_right parameters) groundP_cauchy]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul,map_mul,eval_C]
  rfl

theorem finite_exchange (n : ℕ) :
    ∃ B C, tupleSolution q t (t^n) boundaryB B ∧ tupleSolution q t (t^n) boundaryC C ∧
      ∀ b, B (strictPoly b) = C (weakPoly b) := by
  obtain ⟨B,hB,hb⟩ := (admissible_B n).specialize (s := sqrtQ) rfl ground_independent boundaryB_ne
  obtain ⟨C,hC,hc⟩ := (admissible_C n).specialize (s := sqrtQ) rfl ground_independent boundaryC_ne
  refine ⟨B,C,hB,hC,fun b => ?_⟩
  rw [strictPoly,weakPoly,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hB' : rankValue (t^n) (momentB i) (B (translateP 1 (groundP i))) := hb _
  have hC' : rankValue (t^n) (momentC i) (C (groundP i)) := by
    have H := hc (translateP 0 (groundP i))
    rw [translateP_zero] at H
    simpa only [momentC,rankMoment,translateP_zero,groundP] using H
  have E := (rankValue_const (t^n) (cMinus i)).mul hB'
  rw [moment_exchange] at E
  exact E.unique (IsFractionRing.injective _ _) ((rankValue_const (t^n) (cPlus i)).mul hC')

end
end BCMacdonald.Generic
