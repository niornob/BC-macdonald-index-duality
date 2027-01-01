import Proof.VertexModes

/-! A symmetric kernel intertwines the operator with its transpose.
Contraction avoids both rank calculations and a tensor product basis. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F I : Type*} [Field F]

theorem contract_interchange (f : MvPolynomial ℕ F)
    (L M : MvPolynomial ℕ F →ₗ[F] F) :
    M (contractKernel f L) = L (contractKernel f M) := by
  simp only [contractKernel, map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun d _ => by ring

variable [Infinite F] {f : MvPolynomial ℕ F} {A : Module.End F (MvPolynomial ℕ F)}
  {e : I → F} {P : Module.Basis I F (MvPolynomial ℕ F)}

theorem contract_operator
    (hs : ∀ x y, eval x (A (pairArg y f)) = eval y (A (pairArg x f)))
    (L : MvPolynomial ℕ F →ₗ[F] F) :
    A (contractKernel f L) = contractKernel f (L.comp A) := by
  apply MvPolynomial.funext
  intro x
  let M := (aeval x).toLinearMap.comp A
  have he : contractKernel f M = A (pairArg x f) := by
    apply MvPolynomial.funext
    intro y
    rw [eval_contractKernel]
    exact hs x y
  rw [eval_contractKernel]
  change M (contractKernel f L) = L (A (pairArg x f))
  rw [contract_interchange, he]

theorem contract_coord_eigen
    (hs : ∀ x y, eval x (A (pairArg y f)) = eval y (A (pairArg x f)))
    (he : ∀ i, A (P i) = e i • P i) (i : I) :
    A (contractKernel f (P.coord i)) = e i • contractKernel f (P.coord i) := by
  rw [contract_operator hs]
  apply MvPolynomial.funext
  intro x
  rw [eval_contractKernel, smul_eq_C_mul, map_mul, eval_C, eval_contractKernel]
  exact coord_diagonal P A e he i _

def kernelNorm (P : Module.Basis I F (MvPolynomial ℕ F)) (f : MvPolynomial ℕ F) (i : I) :=
  P.coord i (contractKernel f (P.coord i))

theorem contract_line
    (hs : ∀ x y, eval x (A (pairArg y f)) = eval y (A (pairArg x f)))
    (he : ∀ i, A (P i) = e i • P i) (hi : Function.Injective e) (i : I) :
    contractKernel f (P.coord i) = kernelNorm P f i • P i := by
  classical
  apply P.repr.injective
  ext j
  change P.coord j (contractKernel f (P.coord i)) = P.coord j (kernelNorm P f i • P i)
  rw [map_smul]
  by_cases hj : j = i
  · subst j
    simp [kernelNorm, Module.Basis.coord_apply]
  have hz := coord_diagonal P A e he j (contractKernel f (P.coord i))
  rw [contract_coord_eigen hs he i, map_smul, smul_eq_mul] at hz
  have hc : P.coord j (contractKernel f (P.coord i)) = 0 := by
    exact (mul_eq_zero.mp (show (e i - e j) * P.coord j (contractKernel f (P.coord i)) = 0 by
      rw [sub_mul, hz, sub_self])).resolve_left (sub_ne_zero.mpr (hi.ne (Ne.symm hj)))
  simp [hc, Module.Basis.coord_apply, hj]

omit [Infinite F] in
theorem contract_ne_of_support {p : MvPolynomial ℕ F}
    (L : MvPolynomial ℕ F →ₗ[F] F) (hp : L p ≠ 0) (h : p.support ⊆ f.support) :
    contractKernel f L ≠ 0 := by
  intro hz
  apply hp
  rw [p.as_sum, map_sum]
  refine sum_eq_zero fun d hd => ?_
  have he := coeff_contractKernel f L d
  rw [hz, coeff_zero] at he
  have hL := (mul_eq_zero.mp he.symm).resolve_left (mem_support_iff.mp (h hd))
  rw [show monomial d (coeff d p) = coeff d p • monomial d (1:F) by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one], map_smul, hL, smul_zero]

end
end BCMacdonald.Ward

/-! The Cauchy kernel evaluated in the alphabet of pairwise products.
The polynomial equality for its first vertex action is finite at
every weight, prior to choosing any eigenvectors. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q : F}

def kernelScale (q : F) (i : ℕ) := (1-q^(i+1))⁻¹

def kernelBase (q t : F) (n : ℕ) := pairArg (kernelScale q) (vertexA t n)

theorem eval_kernelBase (q t : F) (n : ℕ) (x : ℕ → F) :
    eval x (kernelBase q t n) = dualRow q t x n := by
  rw [kernelBase, eval_pairArg, eval_vertexA, dualRow, dualRow]
  congr 1
  funext i
  simp only [Alphabet.omegaMap, Shifts.scale, Pi.mul_apply, kernelScale,
    zero_pow (Nat.succ_ne_zero i), sub_zero, div_eq_mul_inv]
  ring

theorem kernelBase_weight (q t : F) (n : ℕ) (y : ℕ → F) :
    HasWeight (pairArg y (kernelBase q t n)) n := by
  intro x a
  simp only [kernelBase, eval_pairArg]
  rw [← vertexA_weight t n (x*y*kernelScale q)]
  congr 2
  funext i
  simp only [Pi.mul_apply, mul_assoc]

theorem dualRow_vertex_shift (hq : q ≠ 0) (hu : Kernel.UnitsAt q) (t : F)
    (x y : ℕ → F) (z : F) (n : ℕ) :
    dualRow q t (replaceLetter x z q⁻¹ * y) n =
      ∑ i ∈ range (n+1), (q⁻¹*z)^i * eval y (vertexA t i) * dualRow q t (x*y) (n-i) := by
  let w : ℕ → F := fun j => ((q⁻¹)^(j+1)-1)*z^(j+1)*y j
  have he : replaceLetter x z q⁻¹ * y = w + x*y := by
    funext j
    simp only [Pi.mul_apply, Pi.add_apply, replaceLetter, w]
    ring
  have hw : w * kernelScale q = fun j => (q⁻¹*z)^(j+1)*y j := by
    funext j
    simp only [w, Pi.mul_apply, kernelScale, mul_pow, inv_pow]
    have hn := pow_ne_zero (j+1) hq
    have hu' := hu (j+1) (Nat.succ_pos j)
    field_simp
  rw [he, Kernel.dualRow_add]
  refine sum_congr rfl fun i _ => ?_
  rw [← eval_kernelBase q t i w, kernelBase, eval_pairArg, hw, vertexA_weight]

theorem vertexShift_kernel (hq : q ≠ 0) (hu : Kernel.UnitsAt q) (t : F)
    (y : ℕ → F) (n : ℕ) :
    vertexShift q⁻¹ (pairArg y (kernelBase q t n)) =
      ∑ i ∈ range (n+1), Polynomial.C (C ((q⁻¹)^i * eval y (vertexA t i)) *
        pairArg y (kernelBase q t (n-i))) * Polynomial.X^i := by
  refine shift_poly_ext fun x z => ?_
  rw [eval_vertexShift, eval_pairArg, eval_kernelBase, dualRow_vertex_shift hq hu,
    Polynomial.eval₂_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, eval_C, eval_pairArg, eval_kernelBase,
    Polynomial.eval₂_X_pow, mul_pow]
  ring

theorem vertex_kernel_eval (hq : q ≠ 0) (hu : Kernel.UnitsAt q) (t : F)
    (x y : ℕ → F) (n : ℕ) :
    eval x (vertexMode q⁻¹ t 0 (pairArg y (kernelBase q t n))) =
      ∑ i ∈ range (n+1), (q⁻¹)^i * eval x (vertexA t i) * eval y (vertexA t i) *
        dualRow q t (x*y) (n-i) := by
  change eval x (modeExtract t 0 (vertexShift q⁻¹ (pairArg y (kernelBase q t n)))) = _
  rw [vertexShift_kernel hq hu, modeExtract_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [modeExtract_monomial]
  simp only [modeFactor, zero_le, if_true, Nat.sub_zero, map_mul,
    eval_C, eval_pairArg, eval_kernelBase]
  ring

theorem vertex_kernel_symm (hq : q ≠ 0) (hu : Kernel.UnitsAt q) (t : F)
    (n : ℕ) (x y : ℕ → F) :
    eval x (vertexLinear q⁻¹ t 0 (pairArg y (kernelBase q t n))) =
      eval y (vertexLinear q⁻¹ t 0 (pairArg x (kernelBase q t n))) := by
  change eval x (vertexMode q⁻¹ t 0 _) = eval y (vertexMode q⁻¹ t 0 _)
  rw [vertex_kernel_eval hq hu, vertex_kernel_eval hq hu, mul_comm y x]
  exact sum_congr rfl fun i _ => by ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {E F I : Type*} [Field E] [Field F] (φ : E →+* F)

theorem map_pairArg (y : ℕ → E) (p : MvPolynomial ℕ E) :
    MvPolynomial.map φ (pairArg y p) = pairArg (φ ∘ y) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pairArg]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_mul]; simp [pairArg]

theorem map_kernelBase [CharZero E] [CharZero F] (q t : E) (n : ℕ) :
    MvPolynomial.map φ (kernelBase q t n) = kernelBase (φ q) (φ t) n := by
  have he : φ ∘ kernelScale q = kernelScale (φ q) := by
    funext j
    simp [kernelScale]
  rw [kernelBase, map_pairArg, map_vertexA, he, kernelBase]

theorem coord_scalar_map (B : Module.Basis I E (MvPolynomial ℕ E))
    (P : Module.Basis I F (MvPolynomial ℕ F)) (h : ∀ i, MvPolynomial.map φ (B i) = P i)
    (i : I) (f : MvPolynomial ℕ E) :
    P.coord i (MvPolynomial.map φ f) = φ (B.coord i f) :=
  repr_scalar_map φ B P h f i

theorem map_contract_coord (B : Module.Basis I E (MvPolynomial ℕ E))
    (P : Module.Basis I F (MvPolynomial ℕ F)) (h : ∀ i, MvPolynomial.map φ (B i) = P i)
    (i : I) (f : MvPolynomial ℕ E) :
    MvPolynomial.map φ (contractKernel f (B.coord i)) =
      contractKernel (MvPolynomial.map φ f) (P.coord i) := by
  ext d
  rw [coeff_map, coeff_contractKernel, coeff_contractKernel, coeff_map, map_mul,
    ← coord_scalar_map φ B P h, map_monomial, map_one]

theorem map_kernelNorm (B : Module.Basis I E (MvPolynomial ℕ E))
    (P : Module.Basis I F (MvPolynomial ℕ F)) (h : ∀ i, MvPolynomial.map φ (B i) = P i)
    (i : I) (f : MvPolynomial ℕ E) :
    φ (kernelNorm B f i) = kernelNorm P (MvPolynomial.map φ f) i := by
  rw [kernelNorm, ← coord_scalar_map φ B P h, map_contract_coord φ B P h, kernelNorm]

theorem kernelNorm_smul (P : Module.Basis I F (MvPolynomial ℕ F))
    (f : MvPolynomial ℕ F) (i : I) (c : F) :
    kernelNorm P (c • f) i = c * kernelNorm P f i := by
  have he : contractKernel (c • f) (P.coord i) = c • contractKernel f (P.coord i) := by
    ext d
    rw [coeff_contractKernel, coeff_smul, coeff_smul, coeff_contractKernel, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [kernelNorm, he, map_smul, smul_eq_mul, kernelNorm]

end
end BCMacdonald.Ward

/-! Termwise differentiation in every power sum. The cutoff below
the weight of the variable is included in the induction. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem pderiv_vertexA_lt (v : F) (j n : ℕ) (hn : n < j+1) :
    pderiv j (vertexA v n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · rw [h, vertexA_zero, pderiv_one]
    have H := congrArg (pderiv j) (vertexA_newton v n)
    rw [pderiv_C_mul, map_sum] at H
    apply mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr h) :
      (C (n:F) : MvPolynomial ℕ F) ≠ 0)
    rw [H, mul_zero]
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [pderiv_mul, ih i hi' (by omega), pderiv_C_mul,
      pderiv_X_of_ne (by omega), zero_mul, mul_zero, mul_zero, add_zero]

theorem pderiv_vertexA_power (v : F) (j n : ℕ) :
    pderiv j (vertexA v (n+(j+1))) =
      C ((1-v^(j+1))/((j+1:ℕ):F)) * vertexA v n := by
  let c := (1-v^(j+1))/((j+1:ℕ):F)
  have hc : ((j+1:ℕ):F) * c = 1-v^(j+1) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H := congrArg (pderiv j) (vertexA_newton v (n+(j+1)))
    rw [pderiv_C_mul, map_sum] at H
    simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, sum_add_distrib] at H
    have H₁ : (∑ i ∈ range (n+(j+1)), pderiv j (vertexA v i) *
        (C (1-v^(n+(j+1)-i)) * X (n+(j+1)-i-1))) = C c * (C (n:F) * vertexA v n) := by
      rw [Nat.add_comm n (j+1), sum_range_add, vertexA_newton, mul_sum]
      rw [sum_eq_zero (s := range (j+1)) (fun i hi => by
        rw [pderiv_vertexA_lt _ _ _ (mem_range.mp hi), zero_mul]), zero_add]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.add_sub_add_left, Nat.add_comm (j+1) i, ih i (mem_range.mp hi), mul_assoc]
    have H₂ : (∑ i ∈ range (n+(j+1)), vertexA v i *
        (C (1-v^(n+(j+1)-i)) * pderiv j (X (n+(j+1)-i-1)))) = vertexA v n * C (1-v^(j+1)) := by
      rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
      · simp
      · intro i hi hin
        have h := mem_range.mp hi
        rw [pderiv_X_of_ne (by omega), mul_zero, mul_zero]
    rw [H₁,H₂] at H
    apply mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : n+(j+1) ≠ 0)) :
      (C ((n+(j+1):ℕ):F) : MvPolynomial ℕ F) ≠ 0)
    change _ = _ * (C c * vertexA v n)
    rw [H, ← hc, map_mul, Nat.cast_add n, map_add]
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

theorem colSize_add_one (d : ℕ →₀ ℕ) (j : ℕ) :
    colSize (d + Finsupp.single j 1) = colSize d + (j+1) := by
  classical
  change Finsupp.sum (d + Finsupp.single j 1) (fun i n => n * (i+1)) = _
  rw [Finsupp.sum_add_index' (by intro i; simp) (by intro i a b; simp [add_mul])]
  simp [colSize, Finsupp.sum, Finsupp.support_single_ne_zero]

theorem powerIndex_induction {P : (ℕ →₀ ℕ) → Prop} (h0 : P 0)
    (hs : ∀ (d : ℕ →₀ ℕ) (j : ℕ), P d → P (d + Finsupp.single j 1))
    (d : ℕ →₀ ℕ) : P d := by
  classical
  induction d using Finsupp.induction with
  | zero => exact h0
  | @single_add j b d hj hb ih =>
      clear hb
      induction b with
      | zero => simpa using ih
      | succ k ihk =>
          have hk : P (Finsupp.single j k + d) := ihk
          have hnext : P ((Finsupp.single j k + d) + Finsupp.single j 1) := by
            exact hs (Finsupp.single j k + d) j hk
          simpa [Finsupp.single_add, add_assoc, add_comm, add_left_comm] using hnext

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

private theorem coeff_pderiv_monomial (m d : ℕ →₀ ℕ) (j : ℕ) (a : F) :
    coeff d (pderiv j (monomial m a)) = (d j + 1 : F) * coeff (d + Finsupp.single j 1) (monomial m a) := by
  rw [pderiv_monomial]
  by_cases hmj : m j = 0
  · have hne : m ≠ d + Finsupp.single j 1 := by
      intro h
      have := congrArg (fun z : ℕ →₀ ℕ => z j) h
      simp [hmj] at this
    simp [coeff_monomial, hmj, hne]
  · have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
    have he : m - Finsupp.single j 1 = d ↔ m = d + Finsupp.single j 1 :=
      tsub_eq_iff_eq_add_of_le hle
    by_cases hh : m = d + Finsupp.single j 1
    · subst m
      simp [coeff_monomial]
      ring
    · have hleft : m - Finsupp.single j 1 ≠ d := fun h => hh (he.mp h)
      simp [coeff_monomial, hleft, hh]

theorem coeff_pderiv_power (p : MvPolynomial ℕ F) (d : ℕ →₀ ℕ) (j : ℕ) :
    coeff d (pderiv j p) = (d j + 1 : F) * coeff (d + Finsupp.single j 1) p := by
  classical
  rw [p.as_sum, map_sum, coeff_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  exact coeff_pderiv_monomial m d j (coeff m p)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem eval_scaled_monomial (a : F) (d : ℕ →₀ ℕ) :
    eval (fun i => a^(i+1)) (monomial d (1:F)) = a^colSize d := by
  rw [eval_monomial, one_mul, colSize, ← Finset.prod_pow_eq_pow_sum]
  unfold Finsupp.prod
  exact prod_congr rfl fun i _ => by rw [Nat.mul_comm (d i), pow_mul]

theorem HasWeight.coeff_eq_zero [Infinite F] {f : MvPolynomial ℕ F} {n : ℕ}
    (hf : HasWeight f n) {a : F} (ha : Function.Injective (fun i : ℕ => a^i)) {d : ℕ →₀ ℕ}
    (hd : colSize d ≠ n) : coeff d f = 0 := by
  have he := congrArg (coeff d) (hf.dilate_eq a)
  change coeff d (pairArg (fun i => a^(i+1)) f) = _ at he
  rw [coeff_pairArg, eval_scaled_monomial, coeff_smul, smul_eq_mul, mul_comm] at he
  exact by_contra fun hn => hd (ha (mul_right_cancel₀ hn he))

end
end BCMacdonald.Ward

/-! No norm formula is needed for nondegeneracy. Removing a part
by differentiation preserves nonvanishing of the coefficient. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem vertexA_coeff_ne (ht : Kernel.UnitsAt t) (d : ℕ →₀ ℕ) :
    coeff d (vertexA t (colSize d)) ≠ 0 := by
  induction d using powerIndex_induction with
  | h0 => simp [colSize, vertexA_zero]
  | hs d j ih =>
    rw [colSize_add_one]
    have he := coeff_pderiv_power (vertexA t (colSize d+(j+1))) d j
    rw [pderiv_vertexA_power, coeff_C_mul] at he
    intro hz
    rw [hz, mul_zero] at he
    exact mul_ne_zero (div_ne_zero (ht _ (Nat.succ_pos j))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))) ih he

theorem kernelBase_coeff_ne (hq : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t) (d : ℕ →₀ ℕ) :
    coeff d (kernelBase q t (colSize d)) ≠ 0 := by
  rw [kernelBase, coeff_pairArg, eval_monomial, one_mul, Finsupp.prod]
  exact mul_ne_zero (vertexA_coeff_ne ht d) (prod_ne_zero_iff.mpr fun j _ =>
    pow_ne_zero _ (inv_ne_zero (hq (j+1) (Nat.succ_pos j))))

theorem kernelBase_support (hq : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    {a : F} (ha : Function.Injective (fun i : ℕ => a^i)) {n : ℕ} {p : MvPolynomial ℕ F}
    (hp : HasWeight p n) : p.support ⊆ (kernelBase q t n).support := by
  intro d hd
  have he : colSize d = n := by_contra fun hn =>
    mem_support_iff.mp hd (hp.coeff_eq_zero ha hn)
  rw [← he]
  exact mem_support_iff.mpr (kernelBase_coeff_ne hq ht d)

end
end BCMacdonald.Ward

/-! A Cauchy expansion at any parameters for which the zero-mode
spectrum separates partitions and the power-sum coefficients are units. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

def colShapesAt (n : ℕ) :=
  ((ColShape.finite_size n).subset (show {d : ColShape | d.size = n} ⊆
    {d : ColShape | d.size ≤ n} from fun _ hd => le_of_eq hd)).toFinset

theorem mem_colShapesAt (n : ℕ) (d : ColShape) : d ∈ colShapesAt n ↔ d.size = n :=
  Set.Finite.mem_toFinset _

variable {F : Type*} [Field F] [CharZero F] {q t a : F}
    {P : Module.Basis ColShape F (MvPolynomial ℕ F)}

theorem exact_weight_sum (hw : ∀ i, HasWeight (P i) i.size)
    (ha : Function.Injective (fun i : ℕ => a^i)) {n : ℕ}
    {p : MvPolynomial ℕ F} (hp : HasWeight p n) :
    p = ∑ i ∈ colShapesAt n, P.coord i p • P i := by
  classical
  apply P.repr.injective
  ext j
  change P.coord j p = P.coord j (∑ i ∈ colShapesAt n, P.coord i p • P i)
  rw [map_sum, sum_eq_single j]
  · simp [Module.Basis.coord_apply]
  · intro i _ hij
    simp [Module.Basis.coord_apply, hij]
  · intro hj
    have hz : P.coord j p = 0 := by
      by_contra hn
      have hh := coord_diagonal P (dilate a).toLinearMap (fun i => a^i.size)
        (fun i => (hw i).dilate_eq a) j p
      change P.coord j (dilate a p) = _ at hh
      rw [hp.dilate_eq, map_smul, smul_eq_mul] at hh
      exact hj ((mem_colShapesAt n j).mpr (ha (mul_right_cancel₀ hn hh.symm)))
    rw [hz, zero_smul, map_zero]

def cauchyNorm (q t : F) (P : Module.Basis ColShape F (MvPolynomial ℕ F)) (d : ColShape) :=
  kernelNorm P (kernelBase q t d.size) d

def CauchyDual (q t : F) (P : Module.Basis ColShape F (MvPolynomial ℕ F)) : Prop :=
  (∀ d, cauchyNorm q t P d ≠ 0) ∧
  ∀ (n : ℕ) (x y : ℕ → F), dualRow q t (x*y) n =
    ∑ d ∈ colShapesAt n, cauchyNorm q t P d * eval x (P d) * eval y (P d)

theorem cauchy_line {e : (ℕ →₀ ℕ) → F} (hq : q ≠ 0) (hu : Kernel.UnitsAt q)
    (he : ∀ i, vertexLinear q⁻¹ t 0 (P i) = e i.mult • P i)
    (hi : Function.Injective e) (i : ColShape) :
    contractKernel (kernelBase q t i.size) (P.coord i) = cauchyNorm q t P i • P i := by
  have hi' : Function.Injective (fun j : ColShape => e j.mult) := by
    rintro ⟨d⟩ ⟨f⟩ h
    exact congrArg ColShape.mk (hi h)
  exact contract_line (A := vertexLinear q⁻¹ t 0) (f := kernelBase q t i.size)
    (P := P) (e := fun j => e j.mult) (vertex_kernel_symm hq hu t i.size) he hi' i

theorem cauchy_of_lines (hu : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    (ha : Function.Injective (fun i : ℕ => a^i)) (hw : ∀ i, HasWeight (P i) i.size)
    (hc : ∀ i : ColShape,
      contractKernel (kernelBase q t i.size) (P.coord i) = cauchyNorm q t P i • P i) :
    CauchyDual q t P := by
  constructor
  · intro i hz
    have hn : P.coord i (P i) ≠ 0 := by
      classical
      simp [Module.Basis.coord_apply]
    apply contract_ne_of_support (P.coord i) hn (kernelBase_support hu ht ha (hw i))
    rw [hc, hz, zero_smul]
  · intro n x y
    rw [← eval_kernelBase, ← eval_pairArg x y,
      exact_weight_sum hw ha (kernelBase_weight q t n y), map_sum]
    refine sum_congr rfl fun i hi' => ?_
    have heq := hc i
    rw [(mem_colShapesAt n i).mp hi'] at heq
    rw [smul_eq_C_mul, map_mul, eval_C, ← eval_contractKernel, heq,
      smul_eq_C_mul, map_mul, eval_C]
    ring

theorem cauchy_of_spectrum {e : (ℕ →₀ ℕ) → F} (hq : q ≠ 0) (hu : Kernel.UnitsAt q) (ht : Kernel.UnitsAt t)
    (ha : Function.Injective (fun i : ℕ => a^i)) (hw : ∀ i, HasWeight (P i) i.size)
    (he : ∀ i, vertexLinear q⁻¹ t 0 (P i) = e i.mult • P i)
    (hi : Function.Injective e) : CauchyDual q t P :=
  cauchy_of_lines hu ht ha hw (cauchy_line (e := e) (P := P) (t := t) hq hu he hi)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def joinedShift (q s : F) : MvPolynomial ℕ F →+* Polynomial (MvPolynomial ℕ F) :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.C (X i) + Polynomial.C
      (C ((q^(i+1)-1)*(s⁻¹)^(i+1) + ((q⁻¹)^(i+1)-1))) * Polynomial.X^(i+1)

theorem joinedShift_X (q s : F) (i : ℕ) :
    joinedShift q s (X i) = Polynomial.C (X i) + Polynomial.C
      (C ((q^(i+1)-1)*(s⁻¹)^(i+1) + ((q⁻¹)^(i+1)-1))) * Polynomial.X^(i+1) := by
  rw [joinedShift, eval₂Hom_X']

theorem joinedShift_coeff_mul_X (q s : F) (f : MvPolynomial ℕ F) (i n : ℕ) :
    (joinedShift q s (f * X i)).coeff n = (joinedShift q s f).coeff n * X i +
      if i+1 ≤ n then (joinedShift q s f).coeff (n-(i+1)) *
        C ((q^(i+1)-1)*(s⁻¹)^(i+1) + ((q⁻¹)^(i+1)-1)) else 0 := by
  rw [map_mul, joinedShift_X, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]

theorem eval_joinedShift (q s : F) (x : ℕ → F) (z : F) (f : MvPolynomial ℕ F) :
    Polynomial.eval₂ (eval x) z (joinedShift q s f) =
      eval (replaceLetter (replaceLetter x (s⁻¹*z) q) z q⁻¹) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [joinedShift, eval_C]
  | add f g hf hg => rw [map_add, Polynomial.eval₂_add, hf, hg, map_add]
  | mul_X f i hf =>
      rw [map_mul, Polynomial.eval₂_mul, hf, joinedShift_X, Polynomial.eval₂_add,
        Polynomial.eval₂_C, eval_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_mul, eval_X, replaceLetter]
      congr 1
      simp [replaceLetter, eval_C]
      ring_nf

theorem joinedShift_zero (q s : F) (f : MvPolynomial ℕ F) :
    (joinedShift q s f).coeff 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [joinedShift]
  | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f i hf => rw [joinedShift_coeff_mul_X, hf, if_neg (by omega), add_zero]

theorem joinedShift_one (q s : F) (f : MvPolynomial ℕ F) :
    (joinedShift q s f).coeff 1 = C ((q-1)*s⁻¹ + (q⁻¹-1)) * pderiv 0 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [joinedShift]
  | add f g hf hg =>
      rw [map_add, Polynomial.coeff_add, hf, hg, (pderiv 0).map_add, map_add, add_mul]
      ring
  | mul_X f i hf =>
      rw [joinedShift_coeff_mul_X, hf, pderiv_mul, map_add, map_mul]
      cases i with
      | zero => simp [joinedShift_zero, mul_add, add_mul, mul_assoc]; ring
      | succ i => simp [pderiv_X_of_ne (Nat.succ_ne_zero i), add_zero, mul_zero]; ring

end
end BCMacdonald.Ward

/-! A common square of input coefficients suffices in both orders of
composition. The mode cutoffs are carried by modeFactor. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {v : F}

def orderedFactor (u t v : F) (l k i j : ℕ) :=
  ∑ h ∈ range (j+1), C (crossCoeff u v h) * modeFactor t l (i+h) * modeFactor v k (j-h)

theorem shift_modeFactor [CharZero F] (u : F) (hv : v ≠ 0) (h1 : v ≠ 1) (k j : ℕ) :
    vertexShift u (modeFactor v k j) =
      ∑ h ∈ range (j+1), Polynomial.C (C (crossCoeff u v h) * modeFactor v k (j-h)) *
        Polynomial.X^h := by
  by_cases hk : k ≤ j
  · rw [show modeFactor v k j = vertexA v (j-k) from if_pos hk, vertexShift_vertexA hv h1]
    trans ∑ h ∈ range (j-k+1),
        Polynomial.C (C (crossCoeff u v h) * modeFactor v k (j-h)) * Polynomial.X^h
    · refine sum_congr rfl fun h hh => ?_
      have := mem_range.mp hh
      rw [modeFactor, if_pos (by omega : k ≤ j-h), Nat.sub_right_comm]
    · refine sum_subset (range_mono (by omega)) fun h hh hne => ?_
      have := mem_range.mp hh
      have := mt mem_range.mpr hne
      simp [modeFactor, show ¬k ≤ j-h by omega]
  · have hh (h : ℕ) : ¬ k ≤ j-h := by omega
    simp [modeFactor,hk,hh]

theorem modeExtract_shift_term (t : F) (l i h : ℕ) (b c : MvPolynomial ℕ F) :
    modeExtract t l ((Polynomial.C b * Polynomial.X^h) *
      (Polynomial.C c * Polynomial.X^i)) = modeFactor t l (i+h) * (b*c) := by
  rw [show (Polynomial.C b * Polynomial.X^h) * (Polynomial.C c * Polynomial.X^i) =
      Polynomial.C (b*c) * Polynomial.X^(i+h) by rw [map_mul, pow_add]; ring,
    modeExtract_monomial]

theorem orderedFactor_apply [CharZero F] (u t : F) (hv : v ≠ 0) (h1 : v ≠ 1) (l k j : ℕ)
    (p : MvPolynomial ℕ F) {N : ℕ} (hN : (vertexShift u p).natDegree < N) :
    vertexMode u t l (modeFactor v k j * p) =
      ∑ i ∈ range N, orderedFactor u t v l k i j * (vertexShift u p).coeff i := by
  change modeExtract t l (vertexShift u (modeFactor v k j * p)) = _
  conv_lhs => rw [map_mul, shift_modeFactor u hv h1, (vertexShift u p).as_sum_range_C_mul_X_pow' hN,
    mul_sum, modeExtract_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, modeExtract_sum, orderedFactor, sum_mul]
  exact sum_congr rfl fun h _ => by rw [modeExtract_shift_term]; ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

theorem vertex_nested_coeff (u w : F) (p : MvPolynomial ℕ F) (i j : ℕ) :
    (vertexShift u ((vertexShift w p).coeff j)).coeff i =
      (vertexShift w ((vertexShift u p).coeff i)).coeff j := by
  induction p using MvPolynomial.induction_on generalizing i j with
  | C a =>
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [vertexShift_C, Polynomial.coeff_C, hi, hj]
  | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p k ih =>
      have hC (r : MvPolynomial ℕ F) (a b : F) (l : ℕ) :
          (vertexShift b (r * C a)).coeff l = (vertexShift b r).coeff l * C a := by
        rw [map_mul, vertexShift_C, Polynomial.coeff_mul_C]
      by_cases hi : k+1 ≤ i <;> by_cases hj : k+1 ≤ j <;>
        simp only [vertexShift_coeff_mul_X, hi, hj, if_true, if_false,
          map_add, Polynomial.coeff_add, hC, map_zero, Polynomial.coeff_zero, ih] <;>
        ring

end
end BCMacdonald.Ward

/-! Composition in either order uses the same finite square of
coefficients of the doubly translated argument. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {v t : F}

def nestedTerm (u w : F) (f : MvPolynomial ℕ F) (i j : ℕ) :=
  (vertexShift u ((vertexShift w f).coeff j)).coeff i

theorem nested_degree (u w : F) (f : MvPolynomial ℕ F) {N : ℕ}
    (hu : (vertexShift u f).natDegree < N) (j : ℕ) :
    (vertexShift u ((vertexShift w f).coeff j)).natDegree < N := by
  refine Nat.lt_of_le_of_lt ?_ hu
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [vertex_nested_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero,
    Polynomial.coeff_zero]

variable [CharZero F]

theorem vertex_product (u t w : F) (hv : v ≠ 0) (h1 : v ≠ 1) (l k : ℕ)
    (f : MvPolynomial ℕ F) {N : ℕ} (hu : (vertexShift u f).natDegree < N)
    (hw : (vertexShift w f).natDegree < N) :
    vertexMode u t l (vertexMode w v k f) =
      ∑ j ∈ range N, ∑ i ∈ range N, orderedFactor u t v l k i j * nestedTerm u w f i j := by
  rw [vertexMode_range w v k _ hw]
  change vertexLinear u t l (∑ j ∈ range N, modeFactor v k j * (vertexShift w f).coeff j) = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => orderedFactor_apply u t hv h1 l k j _ (nested_degree u w f hu j)

theorem bracket_sum (q : F) (ht : t ≠ 0) (h1 : t ≠ 1) (k : ℕ) (f : MvPolynomial ℕ F)
    {N : ℕ} (hu : (vertexShift q f).natDegree < N) (hw : (vertexShift q⁻¹ f).natDegree < N) :
    opBracket (vertexLinear q t⁻¹ 0) (vertexLinear q⁻¹ t k) f =
      ∑ j ∈ range N, ∑ i ∈ range N, (orderedFactor q t⁻¹ t 0 k i j -
        orderedFactor q⁻¹ t t⁻¹ k 0 j i) * nestedTerm q q⁻¹ f i j := by
  change vertexMode q t⁻¹ 0 (vertexMode q⁻¹ t k f) -
    vertexMode q⁻¹ t k (vertexMode q t⁻¹ 0 f) = _
  rw [vertex_product _ _ _ ht h1 _ _ _ hu hw,
    vertex_product _ _ _ (inv_ne_zero ht) (by simpa using h1) _ _ _ hw hu]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_mul, nestedTerm, nestedTerm, vertex_nested_coeff q⁻¹ q f j i]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q : F}

theorem joinedShift_sum (q s : F) (f : MvPolynomial ℕ F) {N : ℕ}
    (hu : (vertexShift q f).natDegree < N) (hw : (vertexShift q⁻¹ f).natDegree < N) :
    joinedShift q s f =
      ∑ j ∈ range N, ∑ i ∈ range N, Polynomial.C (C ((s⁻¹)^i) * nestedTerm q q⁻¹ f i j) *
        Polynomial.X^(i+j) := by
  refine shift_poly_ext fun x z => ?_
  rw [eval_joinedShift, ← eval_vertexShift q⁻¹, Polynomial.eval₂_eq_sum_range' _ hw,
    Polynomial.eval₂_finset_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← eval_vertexShift q x (s⁻¹*z), Polynomial.eval₂_eq_sum_range' _ (nested_degree q q⁻¹ f hu j),
    sum_mul, Polynomial.eval₂_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, eval_C, Polynomial.eval₂_X_pow,
    nestedTerm, mul_pow, pow_add]
  ring

theorem joinedShift_cancel (hq : q ≠ 0) (f : MvPolynomial ℕ F) :
    joinedShift q q f = Polynomial.C f := by
  refine shift_poly_ext fun x z => ?_
  rw [eval_joinedShift, Polynomial.eval₂_C]
  have he : replaceLetter (replaceLetter x (q⁻¹*z) q) z q⁻¹ = x := by
    funext j
    simp only [replaceLetter, mul_pow, inv_pow]
    have hn := pow_ne_zero (j+1) hq
    field_simp
    ring
  rw [he]

end
end BCMacdonald.Ward
