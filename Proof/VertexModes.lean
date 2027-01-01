import Proof.MonicBasis

/-! The two commutator identities (8) suffice for the type A inputs
to the Ward recursion. In particular no branching is postulated. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

/-- The missing operator identities of the type A argument. -/
structure VertexRelations (q t : F) : Prop where
  commute : ∀ f, vertexMode q⁻¹ t 0 (vertexMode q t⁻¹ 0 f) =
    vertexMode q t⁻¹ 0 (vertexMode q⁻¹ t 0 f)
  bracket : ∀ f, opBracket (vertexLinear q t⁻¹ 0)
    (opBracket (vertexLinear q⁻¹ t 0) (pderiv 0).toLinearMap) f =
      ((1-t)*(q⁻¹-1)*((1-t⁻¹)*(q-1))) • pderiv 0 f

theorem VertexRelations.second_diagonal (r : VertexRelations q t)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d) (d : ℕ →₀ ℕ) :
    vertexMode q t⁻¹ 0 (P d) = colEigen q t⁻¹ d • P d :=
  monic_eigen_second (P := P) (A := vertexLinear q⁻¹ t 0) he (colEigen_injective h hq1 ht1)
    hp (vertex_triangular q (show t⁻¹ ≠ 1 by simpa using ht1)) r.commute d

theorem VertexRelations.records [DecidableEq F] (r : VertexRelations q t)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d) :
    let Q := P.reindex ColShape.index
    Q 0 = 1 ∧ VertexData Q ColShape.size ColShape.row ColShape.size q⁻¹ t ∧
      VertexData Q ColShape.size ColShape.row ColShape.size q t⁻¹ := by
  let Q := P.reindex ColShape.index
  have heq (i : ColShape) : Q i = P i.mult := P.reindex_apply _ _
  refine ⟨?_,vertexData_of_bracket (P := Q) h hq1 ht1 ?_ ColShape.card ColShape.cells_le
    ?_ ?_ r.bracket ColShape.padding⟩
  · rw [heq]
    exact colMonic_empty (hp 0)
  · intro i
    rw [heq]
    exact colMonic_weight (hp i.mult)
  · intro i
    rw [heq]
    exact he i.mult
  · intro i
    rw [heq]
    exact r.second_diagonal h hq1 ht1 hp he i.mult

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F]
  (φ : E →+* F)

theorem map_vertexA (v : E) (n : ℕ) :
    MvPolynomial.map φ (vertexA v n) = vertexA (φ v) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · simp [hn, vertexA_zero]
      have h := congrArg (MvPolynomial.map φ) (vertexA_newton v n)
      have hsum : MvPolynomial.map φ
          (∑ i ∈ range n, vertexA v i * (C (1-v^(n-i)) * X (n-i-1))) =
          ∑ i ∈ range n, vertexA (φ v) i * (C (1-(φ v)^(n-i)) * X (n-i-1)) := by
        rw [map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_mul, ih i (mem_range.mp hi), map_mul, map_C, map_sub, map_pow, map_one]
        simp only [map_X]
      rw [map_mul, map_C, hsum] at h
      have h' : C (n : F) * MvPolynomial.map φ (vertexA v n) =
          C (n : F) * vertexA (φ v) n := by
        simpa only [map_C, map_natCast] using h.trans (vertexA_newton (φ v) n).symm
      exact mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) h'

theorem map_ordinaryE (n : ℕ) :
    MvPolynomial.map φ (ordinaryE E n) = ordinaryE F n := by
  have halt (f : MvPolynomial ℕ E) :
      MvPolynomial.map φ (altP E f) = altP F (MvPolynomial.map φ f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [altP]
    | add f g hf hg => simp only [map_add, hf, hg, map_add]
    | mul_X f i hf =>
        rw [map_mul, map_mul, hf, map_mul, map_mul]
        simp [altP]
  rw [ordinaryE, halt, map_vertexA]
  simp [ordinaryE]

theorem map_columnBasis (d : ℕ →₀ ℕ) :
    MvPolynomial.map φ (columnBasis E d) = columnBasis F d := by
  simp only [columnBasis_apply, map_prod, map_pow, map_ordinaryE]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {E F : Type*} [Field E] [Field F] (φ : E →+* F)

theorem map_vertexShift_coeff (u : E) (p : MvPolynomial ℕ E) (j : ℕ) :
    MvPolynomial.map φ ((vertexShift u p).coeff j) =
      (vertexShift (φ u) (MvPolynomial.map φ p)).coeff j := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C a =>
      by_cases hj : j = 0 <;>
        simp [vertexShift_C, Polynomial.coeff_C, MvPolynomial.map_C, hj]
  | add p q hp hq => simp [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
      rw [vertexShift_coeff_mul_X, map_add, map_mul, hp]
      rw [show MvPolynomial.map φ (p * X i) = MvPolynomial.map φ p * X i by simp]
      rw [vertexShift_coeff_mul_X]
      by_cases h : i+1 ≤ j <;>
        simp [h, map_mul, map_C, map_pow, map_sub, map_one, hp]

theorem map_vertexEigen (u v : E) (lam : ℕ → ℕ) (n : ℕ) :
    φ (vertexEigen u v lam n) = vertexEigen (φ u) (φ v) lam n := by
  simp [vertexEigen, map_sum]

end
end BCMacdonald.Ward

/-! The monic eigenbasis is already defined over the q,t field.
The ambient field may include rank, boundary and auxiliary parameters. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {E F : Type*} [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F)

theorem map_vertexMode (u v : E) (k : ℕ) (p : MvPolynomial ℕ E) :
    MvPolynomial.map φ (vertexMode u v k p) =
      vertexMode (φ u) (φ v) k (MvPolynomial.map φ p) := by
  let n := (vertexShift u p).natDegree +
    (vertexShift (φ u) (MvPolynomial.map φ p)).natDegree + 1
  rw [vertexMode_range u v k p (n := n) (by unfold n; omega),
    vertexMode_range _ _ _ _ (n := n) (by unfold n; omega), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_vertexShift_coeff]
  simp only [modeFactor]
  split <;> simp only [map_vertexA, map_zero]

theorem map_colLower {p : MvPolynomial ℕ E} {d : ℕ →₀ ℕ} (h : p ∈ colLower E d) :
    MvPolynomial.map φ p ∈ colLower F d := by
  unfold colLower at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,hj,rfl⟩ := hp
    rw [map_columnBasis]
    exact colLower_single hj
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h1 =>
    rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ h1

theorem eigenbasis_descends {u v : E} (hv : v ≠ 1)
    (hi : Function.Injective (colEigen (φ u) (φ v)))
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode (φ u) (φ v) 0 (P d) = colEigen (φ u) (φ v) d • P d) :
    ∃ B : Module.Basis (ℕ →₀ ℕ) E (MvPolynomial ℕ E), ∀ d, MvPolynomial.map φ (B d) = P d := by
  have hm (d) : φ (colEigen u v d) = colEigen (φ u) (φ v) d := map_vertexEigen φ u v _ _
  have hinj : Function.Injective (colEigen u v) := by
    intro d j hj
    apply hi
    rw [← hm, ← hm, hj]
  obtain ⟨B,hB,hb⟩ := (vertex_triangular u hv).eigenbasis hinj
  refine ⟨B,fun d => monic_eigen_unique (A := vertexLinear (φ u) (φ v) 0) (P := P)
    he hi hp d ?_ ?_⟩
  · have hh := map_colLower φ (hB d)
    rw [map_sub, map_columnBasis] at hh
    exact hh
  · have hh : vertexMode u v 0 (B d) = colEigen u v d • B d := hb d
    change vertexMode _ _ _ _ = _
    rw [← map_vertexMode, hh, smul_eq_C_mul, map_mul, MvPolynomial.map_C, hm, smul_eq_C_mul]

theorem eigenbasis_ground {q t : F} {K : Subfield F} (hqK : q ∈ K) (htK : t ∈ K)
    (ht1 : t ≠ 1) (hi : Function.Injective (colEigen q⁻¹ t))
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d) :
    ∃ B : Module.Basis (ℕ →₀ ℕ) K (MvPolynomial ℕ K),
      ∀ d, MvPolynomial.map K.subtype (B d) = P d :=
  eigenbasis_descends K.subtype (u := (⟨q⁻¹,K.inv_mem hqK⟩ : K)) (v := (⟨t,htK⟩ : K))
    (fun hx => ht1 (congrArg Subtype.val hx)) hi hp he

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {q t s : F} {K : Subfield F}

theorem VertexRelations.typeA (r : VertexRelations q t)
    (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hqK : q ∈ K) (htK : t ∈ K) :
    ∃ (P : Module.Basis ColShape F (MvPolynomial ℕ F))
      (B : Module.Basis ColShape K (MvPolynomial ℕ K)),
      P 0 = 1 ∧ (∀ d, P d - columnBasis F d.mult ∈ colLower F d.mult) ∧
      (∀ d, MvPolynomial.map K.subtype (B d) = P d) ∧
      VertexData P ColShape.size ColShape.row ColShape.size q⁻¹ t ∧
      VertexData P ColShape.size ColShape.row ColShape.size q t⁻¹ := by
  obtain ⟨P,⟨hp,he⟩,_⟩ := monic_typeA_basis h hq1 ht1
  obtain ⟨B,hB⟩ := eigenbasis_ground hqK htK ht1 (colEigen_injective h hq1 ht1) hp he
  obtain ⟨h0,hA,hC⟩ := r.records h hq1 ht1 hp he
  refine ⟨P.reindex ColShape.index,B.reindex ColShape.index,h0,?_,?_,hA,hC⟩
  · intro d
    rw [Module.Basis.reindex_apply]
    exact hp d.mult
  · intro d
    rw [Module.Basis.reindex_apply,Module.Basis.reindex_apply]
    exact hB d.mult

end
end BCMacdonald.Ward

/-! Simultaneous inversion preserves the monic basis whenever the
zero modes commute. The double commutator is unnecessary here. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem monic_basis_inversion (h : AlgebraicIndependent ℚ ![q,t]) (hq1 : q ≠ 1) (ht1 : t ≠ 1)
    (hc : ∀ f, vertexMode q⁻¹ t 0 (vertexMode q t⁻¹ 0 f) =
      vertexMode q t⁻¹ 0 (vertexMode q⁻¹ t 0 f))
    {P : Module.Basis (ℕ →₀ ℕ) F (MvPolynomial ℕ F)}
    (hp : ∀ d, P d - columnBasis F d ∈ colLower F d)
    (he : ∀ d, vertexMode q⁻¹ t 0 (P d) = colEigen q⁻¹ t d • P d)
    (φ : F →+* F) (hq : φ q = q⁻¹) (ht : φ t = t⁻¹) (d : ℕ →₀ ℕ) :
    MvPolynomial.map φ (P d) = P d := by
  have hi := colEigen_injective h hq1 ht1
  have hd : vertexMode q t⁻¹ 0 (P d) = colEigen q t⁻¹ d • P d :=
    monic_eigen_second (P := P) (A := vertexLinear q⁻¹ t 0) he hi hp
      (vertex_triangular q (show t⁻¹ ≠ 1 by simpa using ht1)) hc d
  apply monic_eigen_unique (P := P) (A := vertexLinear q⁻¹ t 0) he hi hp
  · have hh := map_colLower φ (hp d)
    rw [map_sub, map_columnBasis] at hh
    exact hh
  · have hh := congrArg (MvPolynomial.map φ) hd
    rw [map_vertexMode, smul_eq_C_mul, map_mul, MvPolynomial.map_C, colEigen, map_vertexEigen,
      hq, map_inv₀, ht, inv_inv, ← smul_eq_C_mul] at hh
    exact hh

end
end BCMacdonald.Ward

/-! Reduction of both commutators to the two scalar-convolution
identities at k=0 and k=1. The factor t-q has been cancelled. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {q t : F}

theorem opBracket_deriv (u v : F) (p : MvPolynomial ℕ F) :
    opBracket (vertexLinear u v 0) (pderiv 0).toLinearMap p =
      (v-1) • vertexLinear u v 1 p := by
  change vertexMode u v 0 (pderiv 0 p) - pderiv 0 (vertexMode u v 0 p) =
    (v-1) • vertexMode u v 1 p
  rw [← neg_sub, vertex_commutator, smul_eq_C_mul, ← neg_mul, ← map_neg, neg_sub]

theorem vertexRelations_of_modes (hq : q ≠ 0) (ht : t ≠ 0)
    (h0 : ∀ p, opBracket (vertexLinear q t⁻¹ 0) (vertexLinear q⁻¹ t 0) p = 0)
    (h1 : ∀ p, opBracket (vertexLinear q t⁻¹ 0) (vertexLinear q⁻¹ t 1) p =
      ((t-1)*(q-1)^2/(t*q)) • pderiv 0 p) : VertexRelations q t where
  commute p := (sub_eq_zero.mp (h0 p)).symm
  bracket p := by
    let B := vertexLinear q t⁻¹ 0
    let A := vertexLinear q⁻¹ t 0
    let D : Module.End F (MvPolynomial ℕ F) := (pderiv 0).toLinearMap
    change B (opBracket A D p) - opBracket A D (B p) = _
    have hd (f) : opBracket A D f = (t-1) • vertexLinear q⁻¹ t 1 f := opBracket_deriv _ _ _
    rw [hd, hd, map_smul, ← smul_sub]
    change (t-1) • opBracket B (vertexLinear q⁻¹ t 1) p = _
    rw [show opBracket B (vertexLinear q⁻¹ t 1) p = _ from h1 p, smul_smul]
    congr 1
    field_simp
    ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {v : F}

def letterFactor (v : F) (n : ℕ) := if n = 0 then 1 else 1-v

def crossCoeff (u v : F) (n : ℕ) :=
  ∑ i ∈ range (n+1), (letterFactor v i * u^i) * (letterFactor v⁻¹ (n-i) * v^(n-i))

theorem vertexA_single (hv : v ≠ 1) (z : F) (n : ℕ) :
    eval (Alphabet.letter z) (vertexA v n) = letterFactor v n * z^n := by
  classical
  by_cases hn : n = 0
  · simp [hn,letterFactor,vertexA_zero]
  by_cases hz : z = 0
  · subst z
    have he : Alphabet.letter (0:F) = ordinaryPowers (∅ : Finset F) id := by
      funext i; simp [Alphabet.letter,ordinaryPowers]
    rw [he, vertexA_finite (∅ : Finset F) id Function.injective_id.injOn (by simp) hv]
    simp [hn]
  have he : Alphabet.letter z = ordinaryPowers ({z} : Finset F) id := by
    funext i; simp [Alphabet.letter,ordinaryPowers]
  rw [he, vertexA_finite {z} id Function.injective_id.injOn (by simpa using hz) hv]
  simp [weight,letterFactor,hn]

theorem vertexA_negative (hv : v ≠ 0) (z : F) (n : ℕ) :
    eval (-Alphabet.letter z) (vertexA v n) =
      eval (Alphabet.letter (v*z)) (vertexA v⁻¹ n) := by
  rw [eval_vertexA, eval_vertexA, dualRow, dualRow]
  have he : Alphabet.omegaMap v 0 (-Alphabet.letter z) =
      Alphabet.omegaMap v⁻¹ 0 (Alphabet.letter (v*z)) := by
    funext i
    simp only [Alphabet.omegaMap, Shifts.scale, zero_pow (Nat.succ_ne_zero i), sub_zero,
      div_one, Pi.neg_apply, Alphabet.letter, mul_pow, inv_pow]
    have hn := pow_ne_zero (i+1) hv
    field_simp
    ring
  rw [he]

theorem vertexA_cross (hv : v ≠ 0) (h1 : v ≠ 1) (u z : F) (n : ℕ) :
    eval (Alphabet.letter (u*z) + -Alphabet.letter z) (vertexA v n) =
      crossCoeff u v n * z^n := by
  rw [eval_vertexA, Kernel.dualRow_add, crossCoeff, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← eval_vertexA, ← eval_vertexA, vertexA_negative hv, vertexA_single h1,
    vertexA_single (show v⁻¹ ≠ 1 by simpa using h1), mul_pow, mul_pow]
  have hh : z^n = z^i * z^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [hh]
  ring

theorem vertexShift_vertexA (hv : v ≠ 0) (h1 : v ≠ 1) (u : F) (n : ℕ) :
    vertexShift u (vertexA v n) =
      ∑ i ∈ range (n+1), Polynomial.C (C (crossCoeff u v i) * vertexA v (n-i)) *
        Polynomial.X^i := by
  apply shift_poly_ext
  intro x z
  have he : replaceLetter x z u = Alphabet.letter (u*z) + -Alphabet.letter z + x := by
    funext i
    simp only [replaceLetter, Pi.add_apply, Pi.neg_apply, Alphabet.letter, mul_pow]
    ring
  rw [eval_vertexShift, he, eval_vertexA, Kernel.dualRow_add, Polynomial.eval₂_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← eval_vertexA, ← eval_vertexA, vertexA_cross hv h1, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, map_mul, eval_C, Polynomial.eval₂_X_pow]
  ring

end
end BCMacdonald.Ward

/-! The two scalar expansions of H needed for the commutator.
The cleared formula includes t=q. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F] {v : F}

theorem crossCoeff_zero (u v : F) : crossCoeff u v 0 = 1 := by
  simp [crossCoeff,letterFactor]

theorem crossCoeff_one (hv : v ≠ 0) (u : F) :
    crossCoeff u v 1 = (v-1)*(1-u) := by
  simp [crossCoeff,letterFactor,sum_range_succ]
  field_simp
  ring

theorem crossCoeff_rec (hv : v ≠ 0) (u : F) (n : ℕ) :
    crossCoeff u v (n+2) = u * crossCoeff u v (n+1) + (v-1)*(1-u)*v^(n+1) := by
  let f (m i : ℕ) := (letterFactor v i * u^i) * (letterFactor v⁻¹ (m-i) * v^(m-i))
  have hs : (∑ i ∈ range (n+1), f (n+2) (i+1+1)) =
      u * ∑ i ∈ range (n+1), f (n+1) (i+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : n+2-(i+1+1) = n+1-(i+1) := by omega
    simp only [f, he, letterFactor, Nat.succ_ne_zero, if_false, pow_succ u]
    ring
  change (∑ i ∈ range (n+2+1), f (n+2) i) = u * (∑ i ∈ range (n+1+1), f (n+1) i) + _
  have hl (m : ℕ) : f (m+1) 0 = (1-v⁻¹)*v^(m+1) := by simp [f,letterFactor]
  have hr : f (n+2) 1 = ((1-v)*u)*((1-v⁻¹)*v^(n+1)) := by
    simp [f,letterFactor,show n+2-1 = n+1 by omega]
  rw [sum_range_succ', sum_range_succ', hs, sum_range_succ' (f (n+1)), hl, hl, hr]
  rw [show v^(n+2) = v^(n+1)*v from pow_succ _ _]
  field_simp
  ring

theorem crossCoeff_cleared (hv : v ≠ 0) (u : F) (n : ℕ) (hn : 0 < n) :
    (v-u)*crossCoeff u v n = (1-u)*(1-v)*(u^n-v^n) := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => rw [crossCoeff_one hv]; ring
    | succ n ih =>
      rw [crossCoeff_rec hv, pow_succ u (n+1), pow_succ v (n+1)]
      linear_combination u * ih

end
end BCMacdonald.Ward

/-! Type A §7 with natural indices. Both expansions cancel at a=i.
No division by t-q is used in this scalar identity. -/
namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] {q t : F}

def signedCross (q t : F) (a i : ℕ) :=
  (if i ≤ a then crossCoeff q t (a-i) else 0) -
    (if a ≤ i then crossCoeff q⁻¹ t⁻¹ (i-a) else 0)

theorem crossCoeff_reverse (hq : q ≠ 0) (ht : t ≠ 0) (n : ℕ) (hn : 0 < n) :
    (t-q) * (-crossCoeff q⁻¹ t⁻¹ n) =
      (1-q)*(1-t)*((q⁻¹)^n-(t⁻¹)^n) := by
  have he : (t-q) = -(q*t)*(t⁻¹-q⁻¹) := by field_simp; ring
  have hh : q*t*((1-q⁻¹)*(1-t⁻¹)) = (1-q)*(1-t) := by field_simp; ring
  rw [he, neg_mul, neg_mul, mul_neg, neg_neg, mul_assoc,
    crossCoeff_cleared (inv_ne_zero ht) q⁻¹ n hn, ← mul_assoc, hh]

theorem signedCross_cleared (hq : q ≠ 0) (ht : t ≠ 0) (a i : ℕ) :
    (t-q) * signedCross q t a i =
      (1-q)*(1-t)*(q^a*(q⁻¹)^i-t^a*(t⁻¹)^i) := by
  unfold signedCross
  rcases lt_trichotomy i a with h|h|h
  · rw [if_pos h.le, if_neg (not_le.mpr h), sub_zero,
      crossCoeff_cleared ht q _ (Nat.sub_pos_of_lt h), pow_sub₀ _ hq h.le, pow_sub₀ _ ht h.le,
      inv_pow, inv_pow]
  · subst i
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hq, mul_inv_cancel₀ ht]
    simp [crossCoeff_zero]
  · rw [if_neg (not_le.mpr h), if_pos h.le, zero_sub,
      crossCoeff_reverse hq ht _ (Nat.sub_pos_of_lt h)]
    have he (x : F) (hx : x ≠ 0) : (x⁻¹)^(i-a) = x^a*(x⁻¹)^i := by
      rw [pow_sub₀ _ (inv_ne_zero hx) h.le, inv_pow x a, inv_inv, mul_comm]
    rw [he q hq, he t ht]

end
end BCMacdonald.Ward

/-! Pairing an argument with a second alphabet, and contracting
one alphabet of a diagonal power-sum tensor by a linear form. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F]

def pairArg (y : ℕ → F) : MvPolynomial ℕ F →ₐ[F] MvPolynomial ℕ F :=
  aeval fun i => C (y i) * X i

theorem eval_pairArg (x y : ℕ → F) (f : MvPolynomial ℕ F) :
    eval x (pairArg y f) = eval (x*y) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairArg]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, map_mul, eval_X]; simp [pairArg, mul_comm]

theorem pairArg_monomial [Infinite F] (y : ℕ → F) (d : ℕ →₀ ℕ) (c : F) :
    pairArg y (monomial d c) = (c * eval y (monomial d 1)) • monomial d 1 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_pairArg, smul_eq_C_mul, map_mul, eval_C]
  simp only [eval_monomial, Finsupp.prod, Pi.mul_apply, mul_pow, prod_mul_distrib]
  ring

def contractKernel (f : MvPolynomial ℕ F) (L : MvPolynomial ℕ F →ₗ[F] F) :=
  ∑ d ∈ f.support, (coeff d f * L (monomial d 1)) • monomial d (1:F)

theorem eval_contractKernel [Infinite F] (f : MvPolynomial ℕ F)
    (L : MvPolynomial ℕ F →ₗ[F] F) (y : ℕ → F) :
    eval y (contractKernel f L) = L (pairArg y f) := by
  conv_rhs => rw [f.as_sum, map_sum, map_sum]
  rw [contractKernel, map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [pairArg_monomial, map_smul L, smul_eq_mul, smul_eq_C_mul, map_mul, eval_C]
  ring

theorem coeff_contractKernel (f : MvPolynomial ℕ F)
    (L : MvPolynomial ℕ F →ₗ[F] F) (d : ℕ →₀ ℕ) :
    coeff d (contractKernel f L) = coeff d f * L (monomial d 1) := by
  rw [contractKernel, coeff_sum, sum_eq_single d]
  · simp [coeff_smul]
  · intro j _ hj
    simp [coeff_smul, coeff_monomial, hj]
  · intro hd
    simp [notMem_support_iff.mp hd]

theorem coeff_pairArg [Infinite F] (f : MvPolynomial ℕ F) (y : ℕ → F) (d : ℕ →₀ ℕ) :
    coeff d (pairArg y f) = coeff d f * eval y (monomial d 1) := by
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
  rw [sum_eq_single d]
  · simp [pairArg_monomial, coeff_smul]
  · intro j _ hj
    simp [pairArg_monomial, coeff_smul, coeff_monomial, hj]
  · intro hd
    simp [notMem_support_iff.mp hd]

end
end BCMacdonald.Ward
