import Mathlib.Algebra.MvPolynomial.Expand
import Proof.Commutator

/-! A pair of boundary flips. The corrected bilateral relation
reduces to the spectrum relation and two explicit initial values. -/
namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] {t a b : F}

def flipDelta (t a b : F) (i : ℕ) :=
  (a^(i+1) + b^(i+1) - (t/a)^(i+1) - (t/b)^(i+1))/(1-t^(i+1))

def pairFilter (a b : F) (u : ℤ → F) (k : ℤ) := u k - (a+b)*u (k-1) + a*b*u (k-2)

theorem pairFilter_step (ht : t ≠ 0) (a b T : F) (p : ℕ → F) (k : ℤ) :
    pairFilter a b (correctedMode p t T) (k+2) - t * pairFilter a b (correctedMode p t T) k =
      (1-t) * pairFilter a b (spectrum p t T) (k+2) := by
  unfold pairFilter
  rw [show k+2-1 = k-1+2 by omega, show k+2-2 = k-2+2 by omega]
  linear_combination correctedMode_step p ht T k - (a+b)*correctedMode_step p ht T (k-1)
    + (a*b)*correctedMode_step p ht T (k-2)

theorem mode_recurrence_ext (ht : t ≠ 0) {u v : ℤ → F}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hs : ∀ k : ℤ, u (k+2) - t*u k = v (k+2) - t*v k) : u = v := by
  let w := correctedMode (0 : ℕ → F) t 1
  have hm : u (-1) = v (-1) := by
    have hh := hs (-1)
    rw [show (-1:ℤ)+2=1 by decide, h1] at hh
    exact mul_left_cancel₀ ht (sub_right_inj.mp hh)
  have he : (fun k => u k - v k + w k) = w := by
    apply correctedMode_unique _ ht
    · simp [w,h0,correctedMode_zero]
    · simp [w,hm,correctedMode_neg_one]
    · intro k
      dsimp only [w]
      linear_combination hs k + correctedMode_step (0 : ℕ → F) ht 1 k
  funext k
  exact sub_eq_zero.mp (add_right_cancel ((congrFun he k).trans (zero_add _).symm))

def FlipSpectrum (t T a b : F) : Prop :=
  ∀ x : ℕ → F, pairFilter a b (spectrum (powerInput (x+flipDelta t a b)) t T) =
    pairFilter (t/a) (t/b) (spectrum (powerInput x) t (T*a*b/t))

theorem pairFilter_flip (ht : t ≠ 0) (ht1 : t ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    {T : F} (hs : FlipSpectrum t T a b) (x : ℕ → F) :
    pairFilter a b (correctedMode (powerInput (x+flipDelta t a b)) t T) =
      pairFilter (t/a) (t/b) (correctedMode (powerInput x) t (T*a*b/t)) := by
  apply mode_recurrence_ext ht
  · simp only [pairFilter, zero_sub, correctedMode_zero, correctedMode_neg_one,
      correctedMode_neg_two _ ht ht1]
    field_simp
    ring
  · simp only [pairFilter, sub_self, show (1:ℤ)-2 = -1 by decide,
      correctedMode_one _ ht ht1, correctedMode_zero, correctedMode_neg_one]
    change (1-t)*(x 0 + flipDelta t a b 0) - _ + _ =
      (1-t)*x 0 - _ + _
    have ht' := sub_ne_zero.mpr (Ne.symm ht1)
    simp only [flipDelta, zero_add, pow_one]
    field_simp
    ring
  · intro k
    rw [pairFilter_step ht, pairFilter_step ht, hs x]

end
end BCMacdonald.Ward

/-! Transporting all the rows suffices for a boundary flip.
This leaves just the two-sided scalar spectrum identity. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {t T a b : F}

def pairNumerL (a b : F) := (1-lc a*lp (-1))*(1-lc b*lp (-1))

theorem pairNumerL_lp (a b : F) (k : ℤ) :
    pairNumerL a b * lp k =
      lp k - lc (a+b)*lp (k-1) + lc (a*b)*lp (k-2) := by
  rw [pairNumerL, map_add, map_mul, show k-1 = -1+k by omega,
    show k-2 = -1+(-1+k) by omega, ← lp_mul, ← lp_mul, ← lp_mul]
  ring

theorem modeMap_pair_single (x : ℕ → F) (t T a b : F) (k : ℤ) (c : F) :
    modeMap x t T (pairNumerL a b * AddMonoidAlgebra.single k c) =
      c * pairFilter a b (correctedMode x t T) k := by
  rw [← lc_mul_lp, mul_left_comm, modeMap_lc_mul, pairNumerL_lp, map_add, map_sub,
    modeMap_lc_mul, modeMap_lc_mul, modeMap_lp, modeMap_lp, modeMap_lp, pairFilter]

theorem modeMap_flip (ht : t ≠ 0) (ht1 : t ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : FlipSpectrum t T a b) (x : ℕ → F) (g : AddMonoidAlgebra F ℤ) :
    modeMap (powerInput (x+flipDelta t a b)) t T (pairNumerL a b * g) =
      modeMap (powerInput x) t (T*a*b/t) (pairNumerL (t/a) (t/b) * g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g h ig ih => rw [mul_add, map_add, ig, ih, mul_add, map_add]
  | single k c =>
    change modeMap _ _ _ (_ * AddMonoidAlgebra.single k c) =
      modeMap _ _ _ (_ * AddMonoidAlgebra.single k c)
    rw [modeMap_pair_single, modeMap_pair_single, pairFilter_flip ht ht1 ha hb hs]

theorem liftDeleted_translate (x y : ℕ → F) (p : MvPolynomial ℕ F) :
    liftDeleted (powerInput (x+y)) p = liftDeleted (powerInput x) (translateP y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [liftDeleted, translateP]
  | add f g hf hg => rw [map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, hf, map_mul, map_mul]
    congr 1
    simp [translateP, liftDeleted, powerInput]
    ring

theorem polynomialRow_flip [CharZero F] (ht : t ≠ 0) (ht1 : t ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : FlipSpectrum t T a b) (q c d : F) (r : ℕ) (f : MvPolynomial ℕ F) :
    translateP (flipDelta t a b) (polynomialRow q t T (fourNumerL a b c d) r f) =
      polynomialRow q t (T*a*b/t) (fourNumerL (t/a) (t/b) c d) r
        (translateP (flipDelta t a b) f) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_translateP, eval_polynomialRow, eval_polynomialRow, wardRow, wardRow, testNumerL,
    testNumerL, liftDeleted_translate]
  have h4 (u v : F) : fourNumerL u v c d = pairNumerL u v * pairNumerL c d := by
    rw [fourNumerL, pairNumerL, pairNumerL, mul_assoc]
  rw [h4, h4, mul_assoc (pairNumerL a b), mul_assoc (pairNumerL (t/a) (t/b)),
    mul_assoc (pairNumerL a b), mul_assoc (pairNumerL (t/a) (t/b)),
    modeMap_flip ht ht1 ha hb hs]

theorem rowSolution.flip [CharZero F] (ht : t ≠ 0) (ht1 : t ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : FlipSpectrum t T a b) {q c d : F} {L : MvPolynomial ℕ F →ₗ[F] F}
    (hL : rowSolution q t (T*a*b/t) (t/a) (t/b) c d L) :
    rowSolution q t T a b c d (L.comp (translateP (flipDelta t a b)).toLinearMap) := by
  constructor
  · change L (translateP _ 1) = 1
    rw [map_one, hL.1]
  · intro k hk f
    change L (translateP _ _) = 0
    rw [polynomialRow_flip ht ht1 ha hb hs, hL.2 k hk]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t a b : F}

def oneTail (t : F) (x : ℕ → F) : ℤ → F
  | .ofNat n => dualRow 0 t x n
  | .negSucc _ => 0

theorem spectrum_tails (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) (x : ℕ → F) (k : ℤ) :
    (1-t)*spectrum (powerInput x) t T k = oneTail t x k - T^2 * oneTail t⁻¹ x (-k) := by
  have he (v : F) (hv : v ≠ 1) (i : ℕ) :
      dualRow 0 v x (i+1) = (1-v)*positiveW (powerInput x) v (i+1) :=
    (ratioCoeff_vertex (powerInput x) hv (i+1)).symm.trans (if_neg (Nat.succ_ne_zero i))
  match k with
  | .ofNat 0 =>
    change (1-t)*((1-T^2)/(1-t)) = dualRow 0 t x 0 - T^2 * dualRow 0 t⁻¹ x 0
    rw [dualRow_base, dualRow_base, mul_one, mul_div_cancel₀ _ (sub_ne_zero.mpr ht1.symm)]
  | .ofNat (n+1) =>
    change (1-t)*positiveW (powerInput x) t (n+1) = dualRow 0 t x (n+1) - T^2*0
    rw [he t ht1, mul_zero, sub_zero]
  | .negSucc n =>
    change (1-t)*(T^2/t*positiveW (powerInput x) t⁻¹ (n+1)) =
      0 - T^2 * dualRow 0 t⁻¹ x (n+1)
    rw [he t⁻¹ (by simpa using ht1)]
    field_simp
    ring

theorem pairFilter_tails (ht : t ≠ 0) (ht1 : t ≠ 1) (a b T : F) (x : ℕ → F) (k : ℤ) :
    (1-t)*pairFilter a b (spectrum (powerInput x) t T) k =
      pairFilter a b (oneTail t x) k -
        T^2*pairFilter a b (fun j => oneTail t⁻¹ x (-j)) k := by
  unfold pairFilter
  linear_combination spectrum_tails ht ht1 T x k - (a+b)*spectrum_tails ht ht1 T x (k-1)
    + (a*b)*spectrum_tails ht ht1 T x (k-2)

omit [CharZero F] in
theorem pairFilter_reflect (ha : a ≠ 0) (hb : b ≠ 0) (u : ℤ → F) (k : ℤ) :
    pairFilter a b (fun j => u (-j)) k = a*b * pairFilter a⁻¹ b⁻¹ u (2-k) := by
  simp only [pairFilter]
  rw [show -(k-2) = 2-k by omega, show -(k-1) = 2-k-1 by omega,
    show 2-k-2 = -k by omega]
  field_simp
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] {t a b : F}

def FlipTail (t a b : F) : Prop :=
  ∀ x : ℕ → F, pairFilter a b (oneTail t (x+flipDelta t a b)) =
    pairFilter (t/a) (t/b) (oneTail t x)

theorem flipDelta_inv (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (ha : a ≠ 0) (hb : b ≠ 0) :
    flipDelta t⁻¹ a⁻¹ b⁻¹ = flipDelta t a b := by
  funext i
  simp only [flipDelta, div_pow, inv_pow]
  have h1 := pow_ne_zero (i+1) ht
  have h2 := pow_ne_zero (i+1) ha
  have h3 := pow_ne_zero (i+1) hb
  have h4 := hu (i+1) (Nat.succ_pos i)
  have he : 1 - (t^(i+1))⁻¹ = -(1-t^(i+1))/t^(i+1) := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem flipSpectrum_of_tails [CharZero F] (ht : t ≠ 0) (hu : Kernel.UnitsAt t)
    (ha : a ≠ 0) (hb : b ≠ 0) (h : FlipTail t a b) (hi : FlipTail t⁻¹ a⁻¹ b⁻¹)
    (T : F) : FlipSpectrum t T a b := by
  intro x
  funext k
  have ht1 : t ≠ 1 := by
    intro he
    exact hu 1 one_pos (by rw [pow_one, he, sub_self])
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht1.symm)
  have hi' := hi x
  rw [flipDelta_inv ht hu ha hb, ← inv_div', ← inv_div'] at hi'
  rw [pairFilter_tails ht ht1, pairFilter_tails ht ht1, h x, pairFilter_reflect ha hb,
    pairFilter_reflect (div_ne_zero ht ha) (div_ne_zero ht hb), hi']
  field_simp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Symmetric Finset
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F}

def linearShift (t a : F) (i : ℕ) := -(a^(i+1))/(1-t^(i+1))

theorem dualRow_linearShift (hu : Kernel.UnitsAt t) (a : F) (n : ℕ) :
    dualRow 0 t (linearShift t a) (n+1) = if n = 0 then -a else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := dualRow_newton 0 t (linearShift t a) (n+1)
    have hc (i : ℕ) (hi : i < n+1) :
        Shifts.scale t 0 (n+1-i)*linearShift t a (n+1-i-1) = -(a^(n+1-i)) := by
      have hh := Nat.sub_pos_of_lt hi
      rw [linearShift, Shifts.scale, Nat.sub_add_cancel hh, zero_pow hh.ne', sub_zero, div_one,
        mul_div_cancel₀ _ (hu _ hh)]
    rw [sum_range_succ', dualRow_base, hc 0 (Nat.succ_pos n), Nat.sub_zero, one_mul] at he
    cases n with
    | zero => simpa using he
    | succ n =>
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))] at he
      · rw [ih 0 (Nat.succ_pos n), if_pos rfl, hc 1 (by omega), Nat.add_sub_cancel,
          pow_succ' a (n+1)] at he
        rw [if_neg (Nat.succ_ne_zero _)]
        exact (mul_eq_zero.mp (he.trans (by ring))).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      · intro i hi hin
        rw [ih i (mem_range.mp hi), if_neg hin, zero_mul]

theorem oneTail_linearShift (hu : Kernel.UnitsAt t) (a : F) (x : ℕ → F) (k : ℤ) :
    oneTail t (linearShift t a + x) k = oneTail t x k - a*oneTail t x (k-1) := by
  match k with
  | .negSucc n => change (0:F) = 0 - a*0; ring
  | .ofNat 0 =>
    change dualRow 0 t (linearShift t a + x) 0 = dualRow 0 t x 0 - a*0
    simp [dualRow_base]
  | .ofNat (n+1) =>
    rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
      change ((↑(n+1 : ℕ) : ℤ)-1) = ↑n
      omega]
    change dualRow 0 t (linearShift t a + x) (n+1) = dualRow 0 t x (n+1) - a*dualRow 0 t x n
    rw [Kernel.dualRow_add, sum_range_succ', dualRow_base,
      sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
    · simp [dualRow_linearShift hu]
      ring
    · intro i _ hi
      rw [dualRow_linearShift hu, if_neg hi, zero_mul]

theorem pairFilter_linearShift (hu : Kernel.UnitsAt t) (a b : F) (x : ℕ → F) (k : ℤ) :
    pairFilter a b (oneTail t x) k = oneTail t (linearShift t a + (linearShift t b + x)) k := by
  rw [pairFilter, oneTail_linearShift hu, oneTail_linearShift hu, oneTail_linearShift hu,
    show k-1-1 = k-2 by omega]
  ring

theorem flipTail_proved (hu : Kernel.UnitsAt t) (a b : F) : FlipTail t a b := by
  intro x
  funext k
  rw [pairFilter_linearShift hu, pairFilter_linearShift hu]
  have he : linearShift t a + (linearShift t b + (x+flipDelta t a b)) =
      linearShift t (t/a) + (linearShift t (t/b) + x) := by
    funext j
    simp only [Pi.add_apply, linearShift, flipDelta, div_eq_mul_inv]
    ring
  rw [he]

theorem flipSpectrum_proved (ht : t ≠ 0) (hu : Kernel.UnitsAt t) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (T : F) : FlipSpectrum t T a b := by
  have hi : Kernel.UnitsAt t⁻¹ := by
    intro n hn
    rw [inv_pow, Ne, sub_eq_zero, eq_comm, inv_eq_one]
    exact fun h => hu n hn (sub_eq_zero.mpr h.symm)
  exact flipSpectrum_of_tails ht hu ha hb (flipTail_proved hu a b)
    (flipTail_proved hi a⁻¹ b⁻¹) T

theorem pair_flip (ht : t ≠ 0) (hu : Kernel.UnitsAt t) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) {q T c d : F}
    {L M : MvPolynomial ℕ F →ₗ[F] F}
    (hL : ∀ N, rowSolution q t T a b c d N → N = L)
    (hM : rowSolution q t (T*a*b/t) (t/a) (t/b) c d M) (f : MvPolynomial ℕ F) :
    L f = M (translateP (flipDelta t a b) f) := by
  have ht1 : t ≠ 1 := fun h => hu 1 one_pos (by rw [pow_one, h, sub_self])
  exact DFunLike.congr_fun (hL _ (hM.flip ht ht1 ha hb (flipSpectrum_proved ht hu ha hb T))).symm f

end
end BCMacdonald.Ward

/-! A common denominator witness for an involutive substitution.
Keeping both evaluation identities makes injectivity and the square
of the lifted map consequences of the same polynomial induction. -/
namespace BCMacdonald.Ward
open Polynomial
noncomputable section

variable {R F : Type*} [CommRing R] [Field F] {ι σ : R →+* F}

def reversibleAt (ι σ : R →+* F) (x y : F) : Prop :=
  ∃ d r : R, ι d ≠ 0 ∧ σ d ≠ 0 ∧ y * ι d = ι r ∧ x * σ d = σ r

theorem reversibleAt.basic (ι σ : R →+* F) (r : R) :
    reversibleAt ι σ (σ r) (ι r) :=
  ⟨1,r,by simp,by simp,by simp,by simp⟩

theorem reversibleAt.reciprocal {d : R} (h : ι d ≠ 0) (e : σ d = (ι d)⁻¹) :
    reversibleAt ι σ (ι d) (σ d) :=
  ⟨d,1,h,e.symm ▸ inv_ne_zero h,by rw [e, inv_mul_cancel₀ h, map_one],
    by rw [e, mul_inv_cancel₀ h, map_one]⟩

theorem reversibleAt.add {x y u v : F} (h : reversibleAt ι σ x y)
    (g : reversibleAt ι σ u v) : reversibleAt ι σ (x+u) (y+v) := by
  obtain ⟨d,r,hd,hd',hy,hx⟩ := h
  obtain ⟨e,s,he,he',hv,hu⟩ := g
  refine ⟨d*e,r*e+s*d,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hd he
  · rw [map_mul]; exact mul_ne_zero hd' he'
  · simp only [map_mul, map_add, ← hy, ← hv]; ring
  · simp only [map_mul, map_add, ← hx, ← hu]; ring

theorem reversibleAt.mul {x y u v : F} (h : reversibleAt ι σ x y)
    (g : reversibleAt ι σ u v) : reversibleAt ι σ (x*u) (y*v) := by
  obtain ⟨d,r,hd,hd',hy,hx⟩ := h
  obtain ⟨e,s,he,he',hv,hu⟩ := g
  refine ⟨d*e,r*s,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hd he
  · rw [map_mul]; exact mul_ne_zero hd' he'
  · simp only [map_mul, ← hy, ← hv]; ring
  · simp only [map_mul, ← hx, ← hu]; ring

theorem reversibleAt.poly {S : Type*} [CommRing S] (f g : S[X] →+* F)
    (hc : ∀ a, reversibleAt ι σ (f (C a)) (g (C a)))
    (hx : reversibleAt ι σ (f X) (g X)) (p : S[X]) : reversibleAt ι σ (f p) (g p) := by
  induction p using Polynomial.induction_on with
  | C a => exact hc a
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, map_mul g]; exact ih.mul hx

theorem reversibleAt.injective (hι : Function.Injective ι)
    (h : ∀ p, reversibleAt ι σ (ι p) (σ p)) : Function.Injective σ := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨d,r,_,hd,hy,hx⟩ := h p
  have hr : r = 0 := hι (by rw [← hy, hp, zero_mul, map_zero])
  rw [hr, map_zero] at hx
  exact hι (by rw [(mul_eq_zero.mp hx).resolve_right hd, map_zero])

variable [Algebra R F] [IsFractionRing R F]

theorem reversibleAt.involutive (h : ∀ p, reversibleAt (algebraMap R F) σ (algebraMap R F p) (σ p))
    (φ : F →+* F) (he : ∀ p, φ (algebraMap R F p) = σ p) :
    Function.Involutive φ := by
  have hi : φ.comp φ = RingHom.id F := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro p
    obtain ⟨d,r,_,hd,hy,hx⟩ := h p
    have hh := congrArg φ hy
    rw [map_mul, he d, he r] at hh
    rw [RingHom.comp_apply, he p, RingHom.id_apply]
    exact mul_right_cancel₀ hd (hh.trans hx.symm)
  exact fun x => DFunLike.congr_fun hi x

def reversibleEquiv (σ : R →+* F)
    (h : ∀ p, reversibleAt (algebraMap R F) σ (algebraMap R F p) (σ p)) : F ≃+* F :=
  let φ : F →+* F := IsFractionRing.lift (reversibleAt.injective (IsFractionRing.injective R F) h)
  let hf : Function.Involutive φ := reversibleAt.involutive h φ fun _ =>
    IsFractionRing.lift_algebraMap _ _
  { φ with invFun := φ, left_inv := hf, right_inv := hf }

theorem reversibleEquiv_apply (σ : R →+* F)
    (h : ∀ p, reversibleAt (algebraMap R F) σ (algebraMap R F p) (σ p)) (p : R) :
    reversibleEquiv σ h (algebraMap R F p) = σ p :=
  IsFractionRing.lift_algebraMap (reversibleAt.injective (IsFractionRing.injective R F) h) p

end
end BCMacdonald.Ward

/-! The two generically independent parameters really are the squares
of the polynomial indeterminates of the existing coefficient field. -/
namespace BCMacdonald.Generic
open MvPolynomial
noncomputable section

def toBivariate : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R :=
  aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def fromBivariate : R →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)

theorem fromBivariate_to (p : MvPolynomial (Fin 2) ℚ) :
    fromBivariate (toBivariate p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : (fromBivariate.comp toBivariate.toRingHom).comp C = C := Subsingleton.elim _ _
    exact DFunLike.congr_fun he a
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [toBivariate, fromBivariate]

theorem embed_toBivariate (p : MvPolynomial (Fin 2) ℚ) :
    embed (toBivariate p) = aeval ![sqrtQ,sqrtT] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [toBivariate, aeval_C, aeval_C]
    exact (IsScalarTower.algebraMap_apply ℚ R K a).symm
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X]
    fin_cases i <;> simp [toBivariate, sqrtQ, sqrtT]

theorem sqrt_independent : AlgebraicIndependent ℚ ![sqrtQ,sqrtT] := by
  intro p r h
  rw [← embed_toBivariate, ← embed_toBivariate] at h
  exact (show Function.LeftInverse fromBivariate toBivariate from fromBivariate_to).injective
    (embed_injective h)

theorem generic_independent : AlgebraicIndependent ℚ ![q,t] := by
  have he (p : MvPolynomial (Fin 2) ℚ) :
      aeval ![q,t] p = aeval ![sqrtQ,sqrtT] (expand 2 p) := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [expand_C, aeval_C, aeval_C]
    | add p r hp hr => rw [map_add, hp, hr, map_add, map_add]
    | mul_X p i hp =>
      rw [map_mul, hp, aeval_X, map_mul, expand_X, map_mul, map_pow, aeval_X]
      fin_cases i <;> rfl
  intro p r h
  rw [he, he] at h
  exact expand_injective (by decide : 0 < 2) (sqrt_independent h)

end
end BCMacdonald.Generic

namespace BCMacdonald.Generic
open Polynomial Ward
noncomputable section

def evalInverted : R →+* K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) sqrtQ⁻¹) sqrtT⁻¹

theorem evalInverted_sqrtQ : evalInverted (C X) = sqrtQ⁻¹ := by simp [evalInverted]

theorem evalInverted_sqrtT : evalInverted X = sqrtT⁻¹ := by simp [evalInverted]

theorem evalInverted_reversible (p : R) : reversibleAt embed evalInverted (embed p) (evalInverted p) := by
  apply reversibleAt.poly embed evalInverted _ _ p
  · intro r
    change reversibleAt embed evalInverted ((embed.comp C) r) ((evalInverted.comp C) r)
    apply reversibleAt.poly (embed.comp C) (evalInverted.comp C)
    · intro a
      have hh : (embed.comp C).comp C = (evalInverted.comp C).comp (C : ℚ →+* ℚ[X]) :=
        Subsingleton.elim _ _
      have he : embed (C (C a)) = evalInverted (C (C a)) := DFunLike.congr_fun hh a
      change reversibleAt embed evalInverted (embed (C (C a))) (evalInverted (C (C a)))
      rw [he]
      have h := reversibleAt.basic embed evalInverted (C (C a))
      rwa [he] at h
    · exact reversibleAt.reciprocal (d := C X) sqrt_parameters.q_ne evalInverted_sqrtQ
  · exact reversibleAt.reciprocal (d := X) sqrt_parameters.t_ne evalInverted_sqrtT

def groundStar : K ≃+* K := reversibleEquiv evalInverted evalInverted_reversible

theorem groundStar_embed (p : R) : groundStar (embed p) = evalInverted p :=
  reversibleEquiv_apply evalInverted evalInverted_reversible p

theorem groundStar_sqrtQ : groundStar sqrtQ = sqrtQ⁻¹ :=
  (groundStar_embed (C X)).trans evalInverted_sqrtQ

theorem groundStar_sqrtT : groundStar sqrtT = sqrtT⁻¹ :=
  (groundStar_embed X).trans evalInverted_sqrtT

theorem groundStar_q : groundStar q = q⁻¹ := by rw [q, map_pow, groundStar_sqrtQ, inv_pow]

theorem groundStar_t : groundStar t = t⁻¹ := by rw [t, map_pow, groundStar_sqrtT, inv_pow]

theorem groundStar_twice (x : K) : groundStar (groundStar x) = x :=
  groundStar.symm_apply_apply x

end
end BCMacdonald.Generic

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

theorem liftDeleted_sign (φ : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ)
    (hc : ∀ a, φ (lc a) = lc a) (hu : φ (lp 1) = -lp 1)
    (hv : φ (lp (-1)) = -lp (-1)) (x : ℕ → F) (p : MvPolynomial ℕ F) :
    φ (liftDeleted (powerInput (fun i => (-1:F)^(i+1)*x i)) p) =
      liftDeleted (powerInput x) (dilate (-1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [liftDeleted, hc, dilate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, ih, map_mul (dilate (-1:F)), map_mul (liftDeleted (powerInput x))]
    congr 1
    simp [liftDeleted, dilate, powerInput, hc, hu, hv]
    rw [neg_pow (lp 1), neg_pow (lp (-1))]
    ring

end
end BCMacdonald.Ward

/-! Simultaneous inversion interchanges the two tails. Reflecting a
corrected coefficient also shifts its index by two. -/
namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t T : F}

theorem mode_step_tails (ht : t ≠ 0) (h1 : t ≠ 1) (T : F) (x : ℕ → F) (k : ℤ) :
    correctedMode (powerInput x) t T k - t * correctedMode (powerInput x) t T (k-2) =
      oneTail t x k - T^2 * oneTail t⁻¹ x (-k) := by
  have he := correctedMode_step (powerInput x) ht T (k-2)
  rw [sub_add_cancel, spectrum_tails ht h1] at he
  exact he

theorem correctedMode_invert (ht : t ≠ 0) (h1 : t ≠ 1) (hT : T ≠ 0)
    (x : ℕ → F) (k : ℤ) :
    correctedMode (powerInput x) t⁻¹ T⁻¹ (-k-2) =
      (t/T^2) * correctedMode (powerInput x) t T k := by
  have hi := inv_ne_zero ht
  have hi1 : t⁻¹ ≠ 1 := by simpa using h1
  have he : (fun j => (t/T^2) * correctedMode (powerInput x) t T (-j-2)) =
      correctedMode (powerInput x) t⁻¹ T⁻¹ := by
    apply correctedMode_unique _ hi
    · simp only [neg_zero, zero_sub, correctedMode_neg_two _ ht h1]
      field_simp
    · simp only [neg_neg, show (1:ℤ)-2 = -1 by decide, correctedMode_neg_one, mul_zero]
    · intro i
      rw [spectrum_tails hi hi1, inv_inv]
      rw [show -(i+2)-2 = (-i-2)-2 by omega, show -(i+2) = -i-2 by omega]
      have h := mode_step_tails ht h1 T x (-i-2)
      rw [show -(-i-2) = i+2 by omega] at h
      rw [inv_pow]
      field_simp
      simp only [one_div]
      linear_combination -h
  rw [← he]
  simp only [show -(-k-2)-2 = k by omega]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Symmetric
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F}

def letterNeg (x : ℕ → F) (i : ℕ) := (-1:F)^(i+1)*x i

omit [CharZero F] in
theorem sign_integer_neg (F : Type*) [Field F] (k : ℤ) : (-1:F)^(-k) = (-1:F)^k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

theorem oneTail_neg (t : F) (x : ℕ → F) (k : ℤ) :
    oneTail t (letterNeg x) k = (-1:F)^k * oneTail t x k := by
  match k with
  | .negSucc n => simp [oneTail]
  | .ofNat n =>
    change dualRow 0 t (letterNeg x) n = (-1:F)^(n:ℤ)*dualRow 0 t x n
    rw [zpow_natCast, ← eval_vertexA, ← eval_vertexA]
    exact vertexA_weight t n x (-1)

theorem correctedMode_sign (ht : t ≠ 0) (ht1 : t ≠ 1) (T : F) (x : ℕ → F) (k : ℤ) :
    correctedMode (powerInput (letterNeg x)) t T k =
      (-1:F)^k * correctedMode (powerInput x) t T k := by
  have he : (fun i => (-1:F)^i * correctedMode (powerInput x) t T i) =
      correctedMode (powerInput (letterNeg x)) t T := by
    apply correctedMode_unique _ ht
    · simp [correctedMode_zero]
    · simp [correctedMode_neg_one]
    · intro i
      rw [spectrum_tails ht ht1, oneTail_neg, oneTail_neg, sign_integer_neg,
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      have hs := mode_step_tails ht ht1 T x (i+2)
      rw [add_sub_cancel_right] at hs
      norm_num at hs ⊢
      linear_combination (-1:F)^i * hs
  exact congrFun he.symm k

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open AddMonoidAlgebra
noncomputable section

variable {F : Type*} [Field F]

def laurReverse : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ :=
  AddMonoidAlgebra.mapDomainRingHom F (negAddMonoidHom : ℤ →+ ℤ)

theorem laurReverse_single (k : ℤ) (a : F) :
    laurReverse (single k a) = single (-k) a := by
  simp [laurReverse, AddMonoidAlgebra.mapDomainRingHom, -LaurentPolynomial.single_eq_C_mul_T]

theorem laurReverse_lc (a : F) : laurReverse (lc a) = lc a := by
  change laurReverse (single 0 a) = single 0 a
  rw [laurReverse_single, neg_zero]

theorem laurReverse_lp (k : ℤ) :
    laurReverse (lp k : AddMonoidAlgebra F ℤ) = lp (-k) := laurReverse_single k 1

private def signCharacter : Multiplicative ℤ →* AddMonoidAlgebra F ℤ where
  toFun x := single x.toAdd ((-1:F)^x.toAdd)
  map_one' := by
    change single (0:ℤ) ((-1:F)^(0:ℤ)) = 1
    rw [zpow_zero]
    rfl
  map_mul' x y := by
    change single (x.toAdd+y.toAdd) ((-1:F)^(x.toAdd+y.toAdd)) =
      single x.toAdd ((-1:F)^x.toAdd) * single y.toAdd ((-1:F)^y.toAdd)
    rw [single_mul_single, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]

def laurSign : AddMonoidAlgebra F ℤ →+* AddMonoidAlgebra F ℤ :=
  (AddMonoidAlgebra.lift F (AddMonoidAlgebra F ℤ) ℤ signCharacter).toRingHom

theorem laurSign_single (k : ℤ) (a : F) :
    laurSign (single k a) = single k (a*(-1:F)^k) := by
  simp [laurSign, AddMonoidAlgebra.lift_single, signCharacter, smul_eq_mul,
    -LaurentPolynomial.single_eq_C_mul_T]

theorem laurSign_lc (a : F) : laurSign (lc a) = lc a := by
  change laurSign (single 0 a) = single 0 a
  rw [laurSign_single, zpow_zero, mul_one]

theorem laurSign_one : laurSign (lp 1 : AddMonoidAlgebra F ℤ) = -lp 1 := by
  simp [lp, laurSign_single, -LaurentPolynomial.single_eq_C_mul_T]

theorem laurSign_neg_one : laurSign (lp (-1) : AddMonoidAlgebra F ℤ) = -lp (-1) := by
  simp [lp, laurSign_single, -LaurentPolynomial.single_eq_C_mul_T]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t T : F}

theorem modeMap_reverse (ht : t ≠ 0) (ht1 : t ≠ 1) (hT : T ≠ 0)
    (x : ℕ → F) (f : AddMonoidAlgebra F ℤ) :
    modeMap (powerInput x) t⁻¹ T⁻¹ f =
      (t/T^2) * modeMap (powerInput x) t T (lp (-2) * laurReverse f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => rw [map_add, hp, hr, map_add, mul_add, map_add, mul_add]
  | single k c =>
    change modeMap _ _ _ (AddMonoidAlgebra.single k c) =
      _ * modeMap _ _ _ (_ * laurReverse (AddMonoidAlgebra.single k c))
    rw [modeMap_single, laurReverse_single, ← lc_mul_lp, mul_left_comm, modeMap_lc_mul,
      lp_mul, modeMap_lp]
    have he := correctedMode_invert ht ht1 hT x (-2 + -k)
    rw [show -(-2 + -k)-2 = k by omega] at he
    rw [he]
    ring

theorem modeMap_sign (ht : t ≠ 0) (ht1 : t ≠ 1)
    (T : F) (x : ℕ → F) (f : AddMonoidAlgebra F ℤ) :
    modeMap (powerInput (letterNeg x)) t T f =
      modeMap (powerInput x) t T (laurSign f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => rw [map_add, hp, hr, map_add, map_add]
  | single k c =>
    change modeMap _ _ _ (AddMonoidAlgebra.single k c) =
      modeMap _ _ _ (laurSign (AddMonoidAlgebra.single k c))
    rw [modeMap_single, laurSign_single, modeMap_single, correctedMode_sign ht ht1, mul_assoc]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

theorem fourNumer_sign (a b c d : F) :
    laurSign (fourNumerL a b c d) = fourNumerL (-a) (-b) (-c) (-d) := by
  simp only [fourNumerL, map_mul, map_one, map_sub, laurSign_lc, laurSign_neg_one,
    map_neg, neg_mul, mul_neg]

theorem powerNumer_sign (q : F) (r : ℕ) :
    laurSign (powerNumerL q r) = lc ((-1:F)^r) * powerNumerL q r := by
  rw [powerNumerL, map_mul, laurSign_one, map_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [map_mul, map_pow, map_pow, map_mul, laurSign_lc, laurSign_neg_one, laurSign_one,
    mul_neg, neg_pow (lp 1), neg_pow (lc q * lp (-1)), map_pow, map_neg, map_one]
  have hs : (-1 : AddMonoidAlgebra F ℤ)^r =
      (-1) * (-1)^j * (-1)^(r-1-j) := by
    conv_lhs => rw [show r = 1+j+(r-1-j) by omega, pow_add, pow_add, pow_one]
  rw [hs]
  ring

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] [CharZero F] {t : F}

omit [CharZero F] in
theorem testNumer_sign (x : ℕ → F) (q a b c d : F) (r : ℕ) (f : MvPolynomial ℕ F) :
    laurSign (testNumerL (powerInput (letterNeg x)) (fourNumerL a b c d) q r f) =
      lc ((-1:F)^r) * testNumerL (powerInput x) (fourNumerL (-a) (-b) (-c) (-d)) q r
        (dilate (-1) f) := by
  unfold letterNeg
  rw [testNumerL, map_mul, map_mul, fourNumer_sign, powerNumer_sign,
    liftDeleted_sign laurSign laurSign_lc laurSign_one laurSign_neg_one, testNumerL]
  ring

theorem polynomialRow_sign (ht : t ≠ 0) (ht1 : t ≠ 1) (q T a b c d : F)
    (r : ℕ) (f : MvPolynomial ℕ F) :
    dilate (-1) (polynomialRow q t T (fourNumerL a b c d) r f) =
      (-1:F)^r • polynomialRow q t T (fourNumerL (-a) (-b) (-c) (-d)) r (dilate (-1) f) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_dilate, eval_polynomialRow, smul_eq_C_mul, map_mul, eval_C,
    eval_polynomialRow, wardRow, wardRow]
  change modeMap (powerInput (letterNeg x)) t T
      (testNumerL (powerInput (letterNeg x)) (fourNumerL a b c d) q r f) = _
  rw [modeMap_sign ht ht1, testNumer_sign, modeMap_lc_mul]

theorem rowSolution.sign (ht : t ≠ 0) (ht1 : t ≠ 1) {q T a b c d : F}
    {L : MvPolynomial ℕ F →ₗ[F] F} (h : rowSolution q t T (-a) (-b) (-c) (-d) L) :
    rowSolution q t T a b c d (L.comp (dilate (-1)).toLinearMap) := by
  constructor
  · change L (dilate _ 1) = 1
    rw [map_one, h.1]
  · intro r hr f
    change L (dilate _ _) = 0
    rw [polynomialRow_sign ht ht1, map_smul, h.2 r hr, smul_zero]

end
end BCMacdonald.Ward

/-! The sign of a completed B moment is that of its homogeneous
degree. Its fixed extra letter changes sign under the first pair flip. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {t q T a b c d s u v : F}
  {L M : MvPolynomial ℕ F →ₗ[F] F}

theorem rowSolution.swapBoth (h : rowSolution q t T a b c d L) :
    rowSolution q t T b a d c L := by
  have he : fourNumerL b a d c = fourNumerL a b c d := by unfold fourNumerL; ring
  unfold rowSolution
  rw [he]
  exact h

theorem rowSolution.swapPairs (h : rowSolution q t T a b c d L) :
    rowSolution q t T c d a b L := by
  have he : fourNumerL c d a b = fourNumerL a b c d := by unfold fourNumerL; ring
  unfold rowSolution
  rw [he]
  exact h

theorem flipDelta_B (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (i : ℕ) :
    flipDelta t t (-1) i + 1 = (-1:F)^(i+1) := by
  have hn := hu _ (Nat.succ_pos i)
  rw [flipDelta, div_self ht, one_pow, div_neg, div_one, neg_pow t]
  field_simp
  ring

theorem flipDelta_C (ht : t ≠ 0) (hu : u^2 = t) :
    flipDelta t u (-u) = 0 := by
  have hn : u ≠ 0 := by intro h; simp [h, Ne.symm ht] at hu
  have he : t/u = u := (div_eq_iff hn).mpr (by rw [← hu, sq])
  funext i
  rw [flipDelta, div_neg, he, Pi.zero_apply]
  ring

variable [CharZero F]

theorem flip_B_letter (ht : t ≠ 0) (hu : Kernel.UnitsAt t)
    {f : MvPolynomial ℕ F} {n : ℕ} (hw : HasWeight f n) :
    dilate (-1) (translateP (flipDelta t t (-1)) (translateP 1 f)) =
      (-1:F)^n • translateP 1 f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_dilate, eval_translateP, eval_translateP, smul_eq_C_mul, map_mul, eval_C,
    eval_translateP, ← hw (x+1) (-1)]
  congr 2
  funext i
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.one_apply, add_assoc,
    flipDelta_B ht hu, mul_add, mul_one]

theorem completed_B_parity (ht : t ≠ 0) (hu : Kernel.UnitsAt t)
    (hL : ∀ N, rowSolution q t T t (-1) s (-s) N → N = L)
    (hM : rowSolution q t (-T) t (-1) s (-s) M)
    {f : MvPolynomial ℕ F} {n : ℕ} (hw : HasWeight f n) :
    L (translateP 1 f) = (-1:F)^n * M (translateP 1 f) := by
  have ht1 : t ≠ 1 := fun h => hu 1 one_pos (by rw [pow_one, h, sub_self])
  have hs : rowSolution q t (T*t*(-1)/t) (t/t) (t/(-1)) s (-s)
      (M.comp (dilate (-1)).toLinearMap) := by
    apply rowSolution.sign ht ht1
    rw [div_self ht, div_neg, div_one, neg_neg, neg_neg, show T*t*(-1)/t = -T by field_simp]
    exact hM.swapBoth
  rw [pair_flip ht hu ht (neg_ne_zero.mpr one_ne_zero) hL hs]
  change M (dilate (-1) _) = _
  rw [flip_B_letter ht hu hw, map_smul, smul_eq_mul]

theorem completed_C_parity (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (he : u^2 = t)
    (hL : ∀ N, rowSolution q t T u (-u) v (-v) N → N = L)
    (hM : rowSolution q t (-T) u (-u) v (-v) M)
    (f : MvPolynomial ℕ F) : L f = M f := by
  have hn : u ≠ 0 := by intro h; simp [h, Ne.symm ht] at he
  have ha : t/u = u := (div_eq_iff hn).mpr (by rw [← he, sq])
  have hs : rowSolution q t (T*u*(-u)/t) (t/u) (t/(-u)) v (-v) M := by
    rw [div_neg, ha, show T*u*(-u)/t = -T by rw [← he]; field_simp]
    exact hM
  rw [pair_flip ht hu hn (neg_ne_zero.mpr hn) hL hs, flipDelta_C ht he]
  congr 1
  apply MvPolynomial.funext
  intro x
  rw [eval_translateP, add_zero]

theorem completed_C_odd (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hL : rowSolution q t T u (-u) v (-v) L)
    (hu : ∀ N, rowSolution q t T u (-u) v (-v) N → N = L)
    {f : MvPolynomial ℕ F} {n : ℕ} (hw : HasWeight f n) (hn : Odd n) : L f = 0 := by
  have hs : rowSolution q t T u (-u) v (-v) (L.comp (dilate (-1)).toLinearMap) := by
    apply rowSolution.sign ht ht1
    rw [neg_neg, neg_neg]
    exact hL.swapBoth
  have he : L (dilate (-1) f) = L f := DFunLike.congr_fun (hu _ hs) f
  rw [hw.dilate_eq, map_smul, smul_eq_mul, hn.neg_one_pow, neg_one_mul] at he
  exact neg_eq_self.mp he

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {t T q : F} {b : Fin 4 → F}

def tupleSolution (q t T : F) (b : Fin 4 → F) :=
  rowSolution q t T (b 0) (b 1) (b 2) (b 3)

def tupleOmega (t T : F) (b : Fin 4 → F) :=
  boundaryOmega t T (b 0) (b 1) (b 2) (b 3)

def flipLetters (t : F) (b : Fin 4 → F) (S : Finset (Fin 4)) (i : Fin 4) :=
  if i ∈ S then t/b i else b i

def flipRank (t T : F) (b : Fin 4 → F) (S : Finset (Fin 4)) :=
  T * (∏ i ∈ S, b i) / t^(S.card/2)

def flipShift (t : F) (b : Fin 4 → F) (S : Finset (Fin 4)) (k : ℕ) :=
  ∑ i ∈ S, (b i^(k+1) - (t/b i)^(k+1))/(1-t^(k+1))

theorem flipRank_compl (t T : F) (b : Fin 4 → F) {S : Finset (Fin 4)} (he : Even S.card) :
    flipRank t T b S * flipRank t T b Sᶜ = tupleOmega t T b := by
  have hh : S.card/2 + Sᶜ.card/2 = 2 := by
    have hc := card_add_card_compl S
    rw [Fintype.card_fin] at hc
    obtain ⟨k,hk⟩ := he
    omega
  rw [flipRank, flipRank, div_mul_div_comm, ← pow_add, hh,
    mul_mul_mul_comm, prod_mul_prod_compl, Fin.prod_univ_four, tupleOmega, boundaryOmega, sq T]

theorem flipShift_pair (t : F) (b : Fin 4 → F) {i j : Fin 4} (h : i ≠ j) :
    flipShift t b {i,j} = flipDelta t (b i) (b j) := by
  funext k
  rw [flipShift, sum_pair h, flipDelta]
  ring

theorem flipShift_full (t : F) (b : Fin 4 → F) :
    flipShift t b univ = flipDelta t (b 0) (b 1) + flipDelta t (b 2) (b 3) := by
  funext k
  rw [flipShift, Fin.sum_univ_four, Pi.add_apply, flipDelta, flipDelta]
  ring

theorem flipRank_pair (t T : F) (b : Fin 4 → F) {i j : Fin 4} (h : i ≠ j) :
    flipRank t T b {i,j} = T*b i*b j/t := by
  rw [flipRank, prod_pair h, card_pair h, ← mul_assoc]
  simp

theorem flipRank_full (t T : F) (b : Fin 4 → F) :
    flipRank t T b univ = T*b 0*b 1/t*b 2*b 3/t := by
  rw [flipRank, Fin.prod_univ_four, card_univ, Fintype.card_fin]
  norm_num
  ring

variable [CharZero F]

theorem translateP_add (x y : ℕ → F) (f : MvPolynomial ℕ F) :
    translateP x (translateP y f) = translateP (x+y) f := by
  apply MvPolynomial.funext
  intro z
  rw [eval_translateP, eval_translateP, eval_translateP, add_assoc]

theorem translateP_zero (f : MvPolynomial ℕ F) : translateP 0 f = f := by
  apply MvPolynomial.funext
  intro z
  rw [eval_translateP, add_zero]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

theorem boundary_flip_prod {F : Type*} [Field F] {t : F} {b : Fin 4 → F}
    (ht : t ≠ 0) (hb : ∀ i, b i ≠ 0) (S : Finset (Fin 4)) :
    (∏ i : Fin 4, if i ∈ S then t / b i else b i) * (∏ i ∈ S, b i)^2 =
      t^S.card * ∏ i : Fin 4, b i := by
  classical
  have hsq : (∏ i ∈ S, b i)^2 = ∏ i : Fin 4, if i ∈ S then b i^2 else 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_ite_mem_eq]
  rw [hsq, ← Finset.prod_mul_distrib]
  have hpoint (i : Fin 4) :
      (if i ∈ S then t / b i else b i) * (if i ∈ S then b i^2 else 1) =
        (if i ∈ S then t else 1) * b i := by
    by_cases hi : i ∈ S
    · simp [hi]
      field_simp [hb i]
    · simp [hi]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  simp

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {t T q : F} {b : Fin 4 → F}

theorem tupleOmega_prod (t T : F) (b : Fin 4 → F) :
    tupleOmega t T b = T^2 * (∏ i, b i)/t^2 := by rw [Fin.prod_univ_four]; rfl

theorem flipOmega (ht : t ≠ 0) (hb : ∀ i, b i ≠ 0) (T : F)
    {S : Finset (Fin 4)} (he : Even S.card) :
    tupleOmega t (flipRank t T b S) (flipLetters t b S) = tupleOmega t T b := by
  have hp : (∏ i, flipLetters t b S i) * (∏ i ∈ S, b i)^2 = t^S.card * ∏ i, b i :=
    boundary_flip_prod ht hb S
  have h2 : (S.card/2)*2 = S.card := by obtain ⟨k,hk⟩ := he; omega
  rw [tupleOmega_prod, tupleOmega_prod, flipRank, div_pow, mul_pow, ← pow_mul, h2,
    div_mul_eq_mul_div, mul_assoc, mul_comm ((∏ i ∈ S, b i)^2), hp]
  field_simp

variable [CharZero F] {M : MvPolynomial ℕ F →ₗ[F] F}

theorem tuple_flip_full (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (hb : ∀ i, b i ≠ 0)
    (hM : tupleSolution q t (flipRank t T b univ) (flipLetters t b univ) M) :
    tupleSolution q t T b (M.comp (translateP (flipShift t b univ)).toLinearMap) := by
  have ht1 : t ≠ 1 := fun h => hu 1 one_pos (by rw [pow_one, h, sub_self])
  have h1 := flipSpectrum_proved ht hu (hb 0) (hb 1) T
  have h2 := flipSpectrum_proved ht hu (hb 2) (hb 3) (T*b 0*b 1/t)
  simp only [tupleSolution, flipRank_full, flipLetters, mem_univ, if_true] at hM
  have hmid := (hM.swapPairs.flip ht ht1 (hb 2) (hb 3) h2).swapPairs
  have hout := hmid.flip ht ht1 (hb 0) (hb 1) h1
  have he : (M.comp (translateP (flipDelta t (b 2) (b 3))).toLinearMap).comp
      (translateP (flipDelta t (b 0) (b 1))).toLinearMap =
      M.comp (translateP (flipShift t b univ)).toLinearMap := by
    apply LinearMap.ext
    intro f
    change M (translateP _ (translateP _ f)) = M (translateP _ f)
    rw [translateP_add, flipShift_full, add_comm]
  rw [he] at hout
  exact hout

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

theorem pair_perm_exists {S : Finset (Fin 4)} (h : S.card = 2) :
    ∃ e : Equiv.Perm (Fin 4), S = {e 0, e 1} := by
  obtain ⟨i, j, hij, rfl⟩ := (Finset.card_eq_two.mp h)
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) i
  let τ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (σ.symm j)
  refine ⟨τ.trans σ, ?_⟩
  have hj0 : σ.symm j ≠ 0 := by
    intro he
    have := congrArg σ he
    simp [σ] at this
    exact hij this.symm
  have hτ0 : τ 0 = 0 := by
    dsimp [τ]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm
  have h0 : (τ.trans σ) 0 = i := by simp [Equiv.trans_apply, hτ0, σ]
  have h1 : (τ.trans σ) 1 = j := by
    simp [Equiv.trans_apply, τ, σ, Equiv.swap_apply_left]
  simp [h0, h1]

theorem lettersFour_perm {F : Type*} [Field F] (b : Fin 4 → F) (e : Equiv.Perm (Fin 4)) :
    lettersFour (b ∘ e) = lettersFour b := by
  have hform (g : Fin 4 → F) : lettersFour g =
      ∏ i : Fin 4, (1 - lc (g i) * lp (-1)) := by
    rw [lettersFour, Fin.prod_univ_four]
    rfl
  rw [hform, hform]
  simpa only [Function.comp_apply] using
    (Equiv.prod_comp e (fun i : Fin 4 => 1 - lc (b i) * lp (-1)))

end
end BCMacdonald.Ward

/-! The even-subset flip of the normalized rows in the moments note,
including the empty and full sets. -/
namespace BCMacdonald.Ward
open MvPolynomial Finset
noncomputable section

variable {F : Type*} [Field F] {t T q : F} {b : Fin 4 → F}
    {L M : MvPolynomial ℕ F →ₗ[F] F}

theorem tupleSolution_perm (e : Equiv.Perm (Fin 4)) :
    tupleSolution q t T (b ∘ e) M ↔ tupleSolution q t T b M := by
  have he : fourNumerL (b (e 0)) (b (e 1)) (b (e 2)) (b (e 3)) =
      fourNumerL (b 0) (b 1) (b 2) (b 3) := lettersFour_perm b e
  simp only [tupleSolution, rowSolution, Function.comp_apply, he]

variable [CharZero F]

theorem tuple_flip_pair (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (hb : ∀ i, b i ≠ 0)
    {S : Finset (Fin 4)} (he : S.card = 2)
    (hM : tupleSolution q t (flipRank t T b S) (flipLetters t b S) M) :
    tupleSolution q t T b (M.comp (translateP (flipShift t b S)).toLinearMap) := by
  obtain ⟨e,rfl⟩ := pair_perm_exists he
  have ht1 : t ≠ 1 := fun h => hu 1 one_pos (by rw [pow_one, h, sub_self])
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have he' := (tupleSolution_perm e).mpr hM
  rw [flipRank_pair _ _ _ h01] at he'
  have hm : rowSolution q t (T*b (e 0)*b (e 1)/t)
      (t/b (e 0)) (t/b (e 1)) (b (e 2)) (b (e 3)) M := by
    simpa [tupleSolution, flipLetters, e.injective.eq_iff] using he'
  rw [flipShift_pair _ _ h01]
  apply (tupleSolution_perm e).mp
  exact hm.flip ht ht1 (hb _) (hb _) (flipSpectrum_proved ht hu (hb _) (hb _) T)

theorem tupleSolution.flip (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (hb : ∀ i, b i ≠ 0)
    {S : Finset (Fin 4)} (he : Even S.card)
    (hM : tupleSolution q t (flipRank t T b S) (flipLetters t b S) M) :
    tupleSolution q t T b (M.comp (translateP (flipShift t b S)).toLinearMap) := by
  have hc := card_le_univ S
  rw [Fintype.card_fin] at hc
  have hcases : S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
    obtain ⟨k,hk⟩ := he
    omega
  rcases hcases with h|h|h
  · have hs := card_eq_zero.mp h
    subst S
    have hl : flipLetters t b ∅ = b := by funext i; simp [flipLetters]
    have hr : flipRank t T b ∅ = T := by simp [flipRank]
    have hp : M.comp (translateP (flipShift t b ∅)).toLinearMap = M := by
      apply LinearMap.ext
      intro f
      change M (translateP _ f) = _
      rw [show flipShift t b ∅ = 0 by funext i; simp [flipShift], translateP_zero]
    rw [hr,hl] at hM
    rw [hp]
    exact hM
  · exact tuple_flip_pair ht hu hb h hM
  · have hs := eq_univ_of_card S (by rw [h, Fintype.card_fin])
    subst S
    exact tuple_flip_full ht hu hb hM

theorem even_flip (ht : t ≠ 0) (hu : Kernel.UnitsAt t) (hb : ∀ i, b i ≠ 0)
    {S : Finset (Fin 4)} (he : Even S.card)
    (hL : ∀ N, tupleSolution q t T b N → N = L)
    (hM : tupleSolution q t (flipRank t T b S) (flipLetters t b S) M)
    (f : MvPolynomial ℕ F) : L f = M (translateP (flipShift t b S) f) :=
  DFunLike.congr_fun (hL _ (tupleSolution.flip ht hu hb he hM)).symm f

end
end BCMacdonald.Ward
