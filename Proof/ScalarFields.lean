import Proof.LeadingTerms

/-! A recurrence for the corrected extraction in the moments note.
After cancellation of the q-factor, one Laurent monomial z^k in the
numerator contributes the mode for z^k/(1-t/z²). The already proved
short-root correction at k+1 is exactly that mode at finite rank. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F]

def correctedMode (p : ℕ → F) (t T : F) (k : ℤ) :=
  shortSpectrum p t T (k+1) - spectrum p t T (k+1)

theorem correctedMode_zero (p : ℕ → F) (t T : F) :
    correctedMode p t T 0 = 1-T := by
  change spectrum p t T 1 + (1-T) - spectrum p t T 1 = _
  ring

theorem correctedMode_neg_one (p : ℕ → F) (t T : F) :
    correctedMode p t T (-1) = 0 := by
  rw [correctedMode, neg_add_cancel]
  change spectrum p t T 0 + 0 - spectrum p t T 0 = _
  ring

theorem correctedMode_step (p : ℕ → F) {t : F} (ht : t ≠ 0) (T : F) (k : ℤ) :
    correctedMode p t T (k+2) - t * correctedMode p t T k = (1-t) * spectrum p t T (k+2) := by
  let S := spectrum p t T
  have pos (j : ℕ) : correctedMode p t T (j-1 : ℤ) = up S t T j := by
    rw [correctedMode, sub_add_cancel]
    change S j + up S t T j - S j = _
    ring
  have neg (j : ℕ) : correctedMode p t T (-(j:ℤ)-1) = down S t T j := by
    rw [correctedMode, sub_add_cancel]
    cases j with
    | zero =>
      rw [Nat.cast_zero, neg_zero]
      exact add_sub_cancel_left _ _
    | succ j =>
      rw [show -((j+1:ℕ):ℤ) = Int.negSucc j by omega]
      exact add_sub_cancel_left _ _
  by_cases hk : -1 ≤ k
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, k = (j:ℤ)-1 := ⟨(k+1).toNat, by omega⟩
    rw [show k+2 = ((j+2:ℕ):ℤ)-1 by omega, pos, hj, pos, up,
      show ((j+2:ℕ):ℤ)-1 = (j:ℤ)+1 by omega]
    exact add_sub_cancel_left _ _
  by_cases he : k = -2
  · rw [he, show (-2:ℤ)+2 = 0 by decide, correctedMode_zero,
      show (-2:ℤ) = -((1:ℕ):ℤ)-1 by decide, neg, down, mul_div_cancel₀ _ ht]
    exact sub_sub_cancel _ _
  obtain ⟨j,hj⟩ : ∃ j : ℕ, k = -((j+2:ℕ):ℤ)-1 := ⟨(-k-3).toNat, by omega⟩
  rw [show k+2 = -(j:ℤ)-1 by omega, neg, hj, neg, down, mul_div_cancel₀ _ ht,
    show -(j:ℤ)-1 = -(j+1:ℤ) by omega]
  exact sub_sub_cancel _ _

variable [Fintype κ] [DecidableEq κ] [CharZero F] {a : κ × Bool → F} {t : F}

theorem correctedMode_eq (L : PairData a t) (k : ℤ) :
    correctedMode (fun j => ∑ i, a i^j) t (t ^ Fintype.card κ) k =
      (1-t) * ∑ i, (a i)^k * (a i)^2 / ((a i)^2-t) * weight univ a t i := by
  rw [correctedMode, shortSpectrum_eq L, spectrum_eq L, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [shortWeight, zpow_add_one₀ (pair_ne_zero a L.pair i)]
  field_simp [sub_ne_zero.mpr (L.edge i)]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal PowerSeries SD3.Graded
noncomputable section

theorem Tracks.unique {n : ℕ} {x : K n} {u v : PowerSeries ℤ}
    (h : Tracks x u) (k : Tracks x v) : u = v := by
  obtain ⟨P,hP,hj⟩ := h
  obtain ⟨Q,hQ,kj⟩ := k
  have hpq : P = Q := injective (hP.trans hQ.symm)
  have hq : qAtom n 0 = 1 := rfl
  have eu : u = project P := by simpa [hq] using (hj 0).symm
  have ev : v = project Q := by simpa [hq] using (kj 0).symm
  calc
    u = project P := eu
    _ = project Q := by rw [hpq]
    _ = v := ev.symm

theorem Tracks.zero {n : ℕ} : Tracks (0 : K n) 0 := by
  refine ⟨0, map_zero _, fun j => ?_⟩
  simp

theorem Tracks.one {n : ℕ} : Tracks (1 : K n) 1 := by
  refine ⟨1, map_one _, fun j => ?_⟩
  simpa [qAtom] using (project_atom (n := n) j 0 1)

theorem Scales.reflect_zero {n : ℕ} {u : PowerSeries ℤ}
    (h : Scales (0 : K n) u) : u = 0 := by
  have hz : Tracks (0 : K n) u := by
    simpa using h Tracks.one
  exact hz.zero_of Tracks.zero

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal Quadratic
noncomputable section

variable {n : ℕ}

def ClearedCT (x : K n) (y : Generic.Half) : Prop :=
  ∃ (D : K n) (d v : PowerSeries ℤ), d ≠ 0 ∧ Scales D d ∧
    Tracks (D*x) v ∧ liftQ v = liftQ d * y

def MatchedScalar (x : K n) (y : Generic.Half) : Prop :=
  ∃ (A B : K n) (a b : PowerSeries ℤ), b ≠ 0 ∧ Scales A a ∧ Scales B b ∧
    B * x = A ∧ liftQ b * y = liftQ a

variable {x x' : K n} {y y' : Generic.Half} {v : PowerSeries ℤ}

theorem Tracks.cleared (h : Tracks x v) : ClearedCT x (liftQ v) := by
  refine ⟨1,1,v,one_ne_zero,Scales.one,?_,?_⟩
  · rw [one_mul]; exact h
  · rw [map_one,one_mul]

theorem Vanishes.cleared (h : Vanishes x) : ClearedCT x 0 := by
  simpa only [map_zero] using Tracks.cleared h

theorem ClearedCT.add (h : ClearedCT x y) (k : ClearedCT x' y') :
    ClearedCT (x+x') (y+y') := by
  obtain ⟨D,d,u,hd,hD,hu,he⟩ := h
  obtain ⟨E,e,v,hd',hE,hv,he'⟩ := k
  refine ⟨D*E,d*e,e*u+d*v,mul_ne_zero hd hd',hD.mul hE,?_,?_⟩
  · rw [mul_add, mul_assoc, mul_assoc, mul_left_comm D E x]
    exact (hE hu).add (hD hv)
  · rw [map_add, map_mul, map_mul, map_mul, he, he']
    ring

theorem ClearedCT.mul_scalar (h : ClearedCT x y) (hs : MatchedScalar x' y') :
    ClearedCT (x'*x) (y'*y) := by
  obtain ⟨D,d,u,hd,hD,hu,he⟩ := h
  obtain ⟨A,B,a,b,hb,hA,hB,hx,hy⟩ := hs
  refine ⟨B*D,b*d,a*u,mul_ne_zero hb hd,hB.mul hD,?_,?_⟩
  · rw [mul_mul_mul_comm B D x' x, hx]
    exact hA hu
  · rw [map_mul, map_mul, he, ← hy]
    ring

theorem liftQ_nonzero {d : PowerSeries ℤ} (h : d ≠ 0) : liftQ d ≠ 0 :=
  fun hz => h (liftQ_injective (hz.trans (map_zero liftQ).symm))

theorem ClearedCT.unique (h : ClearedCT x y) (k : ClearedCT x y') : y = y' := by
  obtain ⟨D,d,u,hd,hD,hu,he⟩ := h
  obtain ⟨E,e,v,hd',hE,hv,he'⟩ := k
  have h₁ := hE hu
  rw [mul_left_comm E D x] at h₁
  have hs : e*u = d*v := h₁.unique (hD hv)
  have heq := congrArg liftQ hs
  rw [map_mul, map_mul, he, he', ← mul_assoc, ← mul_assoc, mul_comm (liftQ e) (liftQ d)] at heq
  exact mul_left_cancel₀ (mul_ne_zero (liftQ_nonzero hd) (liftQ_nonzero hd')) heq

theorem ClearedCT.project (h : ClearedCT x y) (k : Tracks x v) : liftQ v = y :=
  k.cleared.unique h

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal Quadratic MvPolynomial
noncomputable section

structure LevelScalars (n : ℕ) (F : Type*) [Field F] where
  q : F
  torusMap : F →+* K n
  seriesMap : F →+* Generic.Half
  q_eq : torusMap q = Q n
  matched : ∀ c, MatchedScalar (torusMap c) (seriesMap c)

variable {n m e : ℕ} {F : Type*} [Field F]

def levelMass (n m e : ℕ) : Generic.Half := liftQ (project (base n (1+e) m))

theorem levelMass_ne (n : ℕ) (hm : 0 < m) (he : e = 0 ∨ e = 1) :
    levelMass n m e ≠ 0 := by
  rcases he with rfl | rfl
  · have h := liftQ_mass _ (mass_ne_zero n 1 m (Or.inl rfl) hm)
    rw [ct_mass] at h
    exact h
  · have h := liftQ_mass _ (mass_ne_zero n 2 m (Or.inr rfl) hm)
    rw [ct_mass] at h
    exact h

namespace LevelScalars
variable (A : LevelScalars n F)

variable {A} {p p' : MvPolynomial (Fin n) F} {z z' : Generic.Half}

end LevelScalars
end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Kernel.Formal PowerSeries Polynomial
noncomputable section

def torusPoly (n : ℕ) : Polynomial ℤ →+* K n :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (Q n)

def seriesPoly : Polynomial ℤ →+* PowerSeries ℤ :=
  Polynomial.eval₂RingHom (Int.castRingHom _) PowerSeries.X

theorem scales_poly (n : ℕ) (p : Polynomial ℤ) :
    Scales (torusPoly n p) (seriesPoly p) := by
  have cNat (k : ℕ) : Scales (k : K n) (k : PowerSeries ℤ) := by
    induction k with
    | zero => simpa using (Scales.one (n := n)).sub (Scales.one (n := n))
    | succ k ih =>
      simpa only [Nat.cast_succ] using ih.add (Scales.one (n := n))
  have cInt (z : ℤ) : Scales ((z : K n)) (z : PowerSeries ℤ) := by
    cases z with
    | ofNat k => exact cNat k
    | negSucc k =>
      have hz : Scales (0 : K n) (0 : PowerSeries ℤ) :=
        by simpa using (Scales.one (n := n)).sub (Scales.one (n := n))
      simpa using hz.sub (cNat (k+1))
  have hC (z : ℤ) : Scales (torusPoly n (C z)) (seriesPoly (C z)) := by
    simpa [torusPoly, seriesPoly] using cInt z
  have hX : Scales (torusPoly n X) (seriesPoly X) := by
    simpa [torusPoly, seriesPoly] using scales_Q n
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa [torusPoly, seriesPoly] using hp.add hq
  | monomial k z =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      exact (hC z).mul (hX.pow k)

theorem seriesPoly_injective : Function.Injective seriesPoly := by
  have hmap : seriesPoly = Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [seriesPoly, Polynomial.coeToPowerSeries.ringHom]
    · simp [seriesPoly, Polynomial.coeToPowerSeries.ringHom]
  intro p q h
  rw [hmap] at h
  exact Polynomial.coe_injective ℤ h

end
end BCMacdonald.Ward

/-! The two compatible embeddings of ℚ(q), represented as Frac(ℤ[q]).
Only the q-coordinate is a scalar in the torus. -/
namespace BCMacdonald.Ward
open Kernel.Formal Quadratic
noncomputable section

theorem torusPoly_injective (n : ℕ) : Function.Injective (torusPoly n) := by
  intro p r h
  have he := scales_poly n (p-r)
  rw [map_sub, h, sub_self] at he
  have hv := he.reflect_zero
  rw [map_sub, sub_eq_zero] at hv
  exact seriesPoly_injective hv

abbrev LevelField := FractionRing (Polynomial ℤ)

def levelQ : LevelField := algebraMap (Polynomial ℤ) LevelField Polynomial.X

def torusScalar (n : ℕ) : LevelField →+* K n :=
  IsFractionRing.lift (torusPoly_injective n)

def seriesScalar : LevelField →+* Generic.Half :=
  IsFractionRing.lift (g := liftQ.comp seriesPoly)
    (liftQ_injective.comp seriesPoly_injective)

theorem torusScalar_poly (n : ℕ) (p : Polynomial ℤ) :
    torusScalar n (algebraMap (Polynomial ℤ) LevelField p) = torusPoly n p :=
  IsFractionRing.lift_algebraMap _ _

theorem seriesScalar_poly (p : Polynomial ℤ) :
    seriesScalar (algebraMap (Polynomial ℤ) LevelField p) = liftQ (seriesPoly p) :=
  IsFractionRing.lift_algebraMap (g := liftQ.comp seriesPoly) _ _

theorem torusScalar_q (n : ℕ) : torusScalar n levelQ = Q n := by
  rw [levelQ, torusScalar_poly]
  simp [torusPoly]

theorem seriesScalar_q : seriesScalar levelQ = Generic.qSeries := by
  rw [levelQ, seriesScalar_poly, ← liftQ_X]
  simp [seriesPoly]

theorem matched_level (n : ℕ) (x : LevelField) :
    MatchedScalar (torusScalar n x) (seriesScalar x) := by
  obtain ⟨p,d,hd,rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℤ) x
  have h := nonZeroDivisors.ne_zero hd
  have hs : seriesPoly d ≠ 0 :=
    fun hz => h (seriesPoly_injective (hz.trans (map_zero _).symm))
  have ht : torusPoly n d ≠ 0 :=
    fun hz => h (torusPoly_injective n (hz.trans (map_zero _).symm))
  refine ⟨_,_,_,_,hs,scales_poly n p,scales_poly n d,?_,?_⟩
  · rw [map_div₀,torusScalar_poly,torusScalar_poly,mul_div_cancel₀ _ ht]
  · rw [map_div₀,seriesScalar_poly,seriesScalar_poly,mul_div_cancel₀ _ (liftQ_nonzero hs)]

def levelScalars (n : ℕ) : LevelScalars n LevelField where
  q := levelQ
  torusMap := torusScalar n
  seriesMap := seriesScalar
  q_eq := torusScalar_q n
  matched := matched_level n

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward.LevelScalars
open MvPolynomial Finset Quadratic
noncomputable section

variable {n m e : ℕ} {F : Type*} [Field F] [CharZero F] (A : LevelScalars n F)

theorem levelField_charZero : CharZero LevelField :=
  (RingHom.charZero_iff (torusScalar 1).injective).mpr (Kernel.Formal.char_zero 1)

end
end BCMacdonald.Ward.LevelScalars
