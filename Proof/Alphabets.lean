import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Basic
import Proof.Parameters

namespace BCMacdonald.Alphabet

variable {K : Type*} [Field K]

/-- The `r`th power sum of a finite alphabet. -/
def power (U : List K) (r : ℕ) : K := (U.map (fun x => x ^ r)).sum

theorem power_append (U V : List K) (r : ℕ) :
    power (U ++ V) r = power U r + power V r := by
  simp [power]

theorem power_neg (U : List K) (r : ℕ) :
    power (U.map (fun x => -x)) r = (-1 : K)^r * power U r := by
  induction U with
  | nil => simp [power]
  | cons x xs ih =>
      change (-x)^r + power (xs.map (fun x => -x)) r =
        (-1 : K)^r * (x^r + power xs r)
      rw [ih, show -x = (-1 : K) * x by ring, mul_pow]
      ring

end BCMacdonald.Alphabet

namespace BCMacdonald.Alphabet
noncomputable section

variable {K : Type*} [Field K]

def sums (U : List K) : ℕ → K := fun i => power U (i+1)
def letter (x : K) : ℕ → K := fun i => x^(i+1)

def omegaMap (q t : K) (p : ℕ → K) : ℕ → K :=
  fun i => (-1)^i * Shifts.scale q t (i+1) * p i

def minus (q t : K) (U V : List K) : ℕ → K :=
  fun i => power U (i+1) - Shifts.scale q t (i+1) * power V (i+1)

theorem sums_nil : sums ([] : List K) = 0 := by
  funext i
  simp [sums, power]

theorem sums_cons (x : K) (U : List K) : sums (x :: U) = sums U + letter x := by
  funext i
  simp [sums, power, letter, add_comm]

theorem omega_add (q t : K) (p p' : ℕ → K) :
    omegaMap q t (p+p') = omegaMap q t p + omegaMap q t p' := by
  funext i
  simp [omegaMap, mul_add]

/-- Involute after negating each ordinary letter. In degree r the two
signs have exponents r-1 and r, giving a minus in every degree. -/
theorem minus_via_omega (q t : K) (U V : List K) :
    minus q t U V = sums U + omegaMap q t (sums (V.map (fun x => -x))) := by
  funext i
  simp only [minus, sums, Pi.add_apply, omegaMap, power_neg]
  have sg : (-1 : K)^i * (-1)^(i+1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← mul_assoc, mul_right_comm ((-1 : K)^i), sg]
  ring

theorem minus_cons (q t x : K) (U V : List K) :
    minus q t U (x :: V) = minus q t U V + omegaMap q t (letter (-x)) := by
  rw [minus_via_omega, minus_via_omega, List.map_cons, sums_cons, omega_add, add_assoc]

theorem minus_nil (q t : K) (U : List K) : minus q t U [] = sums U := by
  funext i
  simp [minus, sums, power]

end
end BCMacdonald.Alphabet

namespace BCMacdonald.Symmetric
open Alphabet MvPolynomial
noncomputable section

variable {K : Type*} [Field K]

def elementary (z : ℕ → K) (n : ℕ) : K :=
  if n = 0 then 1 else
    (-1)^(n+1) * (∑ ij ∈ Finset.antidiagonal n,
      if h : ij.1 < n then (-1)^ij.1 * elementary z ij.1 * z (ij.2-1) else 0) / (n : K)
termination_by n

variable [CharZero K]

/-- The dual elementary function. The two signs in its Newton recursion
cancel the signs of omegaMap, yielding the complete Macdonald weights. -/
def dualRow (q t : K) (z : ℕ → K) (n : ℕ) := elementary (omegaMap t q z) n

end
end BCMacdonald.Symmetric

namespace BCMacdonald.Symmetric
open Alphabet Finset
noncomputable section

variable {K : Type*} [Field K]

theorem dualRow_base (q t : K) (z : ℕ → K) : dualRow q t z 0 = 1 := by
  rw [dualRow, elementary, if_pos rfl]

variable [CharZero K]

theorem dualRow_newton (q t : K) (z : ℕ → K) (n : ℕ) :
    (n : K) * dualRow q t z n =
      ∑ i ∈ range n, dualRow q t z i * (Shifts.scale t q (n-i) * z (n-i-1)) := by
  by_cases hn : n = 0
  · simp [hn]
  unfold dualRow
  rw [elementary, if_neg hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, dif_neg (lt_irrefl n),
    add_zero, mul_sum]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  dsimp only
  rw [dif_pos lt, omegaMap, show n-i-1+1 = n-i by omega]
  have sg : (-1 : K)^(n+1) * (-1)^i * (-1)^(n-i-1) = 1 := by
    rw [← pow_add, ← pow_add, show n+1+i+(n-i-1) = n+n by omega,
      pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    _ = ((-1 : K)^(n+1) * (-1)^i * (-1)^(n-i-1)) *
        (elementary (omegaMap t q z) i * (Shifts.scale t q (n-i) * z (n-i-1))) := by ring
    _ = _ := by rw [sg,one_mul]

omit [CharZero K] in
private theorem shift_sum (f g w : ℕ → K) (x : K) (n : ℕ) (base : f 0 = g 0)
    (step : ∀ i < n, f (i+1) = g (i+1) - x * g i) :
    (∑ i ∈ range (n+1), f i * w (n+1-i)) =
      (∑ i ∈ range (n+1), g i * w (n+1-i)) - x * ∑ i ∈ range n, g i * w (n-i) := by
  rw [sum_range_succ', sum_range_succ' (fun i => g i * w (n+1-i)), base,
    add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [step i (mem_range.mp hi), Nat.add_sub_add_right, sub_mul, mul_assoc]

omit [CharZero K] in
private theorem shift_powers (f g : ℕ → K) (x : K) (n : ℕ) (base : f 0 = g 0)
    (step : ∀ i < n, f (i+1) = g (i+1) - x * g i) :
    (∑ i ∈ range (n+1), f i * x^(n+1-i)) = x * g n := by
  rw [shift_sum f g (fun j => x^j) x n base step, sum_range_succ]
  have aux : (∑ i ∈ range n, g i * x^(n+1-i)) = x * ∑ i ∈ range n, g i * x^(n-i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, pow_succ]
    ring
  rw [aux, show n+1-n = 1 by omega, pow_one]
  ring

/-- A direct one-letter rule on arbitrary input power sums. -/
theorem dualRow_subtract_of_units {q t : K}
    (uq : ∀ r : ℕ, 0 < r → 1 - q^r ≠ 0) (ut : ∀ r : ℕ, 0 < r → 1 - t^r ≠ 0)
    (z : ℕ → K) (x : K) (n : ℕ) :
    dualRow q t (z + omegaMap q t (letter (-x))) (n+1) =
      dualRow q t z (n+1) - x * dualRow q t z n := by
  let z' := z + omegaMap q t (letter (-x))
  let w := fun r => Shifts.scale t q r * z (r-1)
  have changeLetter (r : ℕ) (hr : 0 < r) :
      Shifts.scale t q r * z' (r-1) = w r - x^r := by
    have inv : Shifts.scale t q r * Shifts.scale q t r = 1 := by
      unfold Shifts.scale
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero (uq r hr) (ut r hr))]
    have letterSub : omegaMap q t (letter (-x)) (r-1) = -(Shifts.scale q t r * x^r) := by
      have e := congrFun (minus_cons q t x [] []) (r-1)
      rw [minus_nil, sums_nil, zero_add] at e
      rw [← e]
      simp [minus, power, Nat.sub_add_cancel hr]
    change Shifts.scale t q r * (z (r-1) + _) = Shifts.scale t q r * z (r-1) - _
    rw [letterSub, ← sub_eq_add_neg, mul_sub, ← mul_assoc, inv, one_mul]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f := dualRow q t z'
    let g := dualRow q t z
    have base : f 0 = g 0 := by simp [f,g,dualRow_base]
    have step : ∀ i < n, f (i+1) = g (i+1) - x * g i := ih
    have e : ((n+1 : ℕ) : K) * f (n+1) =
        ∑ i ∈ range (n+1), f i * (w (n+1-i) - x^(n+1-i)) := by
      rw [show f = dualRow q t z' from rfl, dualRow_newton]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [changeLetter _ (by omega)]
    have g_eq (k : ℕ) : (∑ i ∈ range k, g i * w (k-i)) = (k : K) * g k :=
      (dualRow_newton q t z k).symm
    simp_rw [mul_sub] at e
    rw [sum_sub_distrib, shift_sum f g w x n base step, shift_powers f g x n base step,
      g_eq, g_eq] at e
    change f (n+1) = g (n+1) - x * g n
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n))
    rw [e, Nat.cast_add, Nat.cast_one]
    ring

/-- Ordinary one-letter branching for e_n on *any* sequence, independent
of q and t. At q=t=0 the involution simply alternates the signs. -/
theorem elementary_add (z : ℕ → K) (x : K) (n : ℕ) :
    elementary (z + letter x) (n+1) = elementary z (n+1) + x * elementary z n := by
  have unit : ∀ r : ℕ, 0 < r → 1 - (0 : K)^r ≠ 0 :=
    fun r hr => by simp [zero_pow (Nat.ne_of_gt hr)]
  have inv (w : ℕ → K) : omegaMap 0 0 (omegaMap 0 0 w) = w := by
    funext i
    simp only [omegaMap, Shifts.scale, zero_pow (Nat.succ_ne_zero i), sub_zero,
      div_one, mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have e := dualRow_subtract_of_units unit unit (omegaMap 0 0 z) (-x) n
  simp only [dualRow, neg_neg, omega_add, inv, neg_mul, sub_neg_eq_add] at e
  exact e

end
end BCMacdonald.Symmetric

namespace BCMacdonald.Symmetric
open Alphabet Finset
noncomputable section

variable {K : Type*} [Field K] {q t : K}

theorem shift_input_of_units (ut : ∀ r : ℕ, 0 < r → 1 - t^r ≠ 0) (x : K) :
    letter (q*x) + omegaMap q t (letter (-(t*x))) =
      letter x + omegaMap q t (letter (-x)) := by
  have sub (y : K) (i : ℕ) :
      omegaMap q t (letter (-y)) i = -(Shifts.scale q t (i+1) * y^(i+1)) := by
    have e := congrFun (minus_cons q t y [] []) i
    rw [minus_nil, sums_nil, zero_add] at e
    rw [← e]
    simp [minus, power]
  funext i
  simp only [Pi.add_apply, sub, letter, mul_pow]
  have e : Shifts.scale q t (i+1) * (1-t^(i+1)) = 1-q^(i+1) :=
    div_mul_cancel₀ _ (ut _ (Nat.succ_pos i))
  linear_combination x^(i+1) * e

variable [CharZero K]

theorem qshift_of_units (uq : ∀ r : ℕ, 0 < r → 1 - q^r ≠ 0)
    (ut : ∀ r : ℕ, 0 < r → 1 - t^r ≠ 0) (z : ℕ → K) (x : K) (n : ℕ) :
    dualRow q t (z + letter (q*x)) (n+1) - (t*x) * dualRow q t (z + letter (q*x)) n =
    dualRow q t (z + letter x) (n+1) - x * dualRow q t (z + letter x) n := by
  rw [← dualRow_subtract_of_units uq ut, ← dualRow_subtract_of_units uq ut, add_assoc z,
      shift_input_of_units ut, ← add_assoc]

theorem dualRow_letter_scale (q t x : K) (n : ℕ) :
    dualRow q t (letter x) n = x^n * dualRow q t (letter 1) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn,dualRow_base]
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hn)
    rw [dualRow_newton, mul_left_comm (n : K) (x^n), dualRow_newton, mul_sum]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [ih _ lt, letter, letter, one_pow, mul_one, show n-i-1+1 = n-i by omega]
    have e : x^i * x^(n-i) = x^n := by rw [← pow_add, Nat.add_sub_of_le lt.le]
    linear_combination dualRow q t (letter 1) i * Shifts.scale t q (n-i) * e

/-- Finite product for the x^n coefficient of Φ(x). -/
def phiCoeff (q t : K) (n : ℕ) := ∏ i ∈ range n, (1-t*q^i)/(1-q^(i+1))

end
end BCMacdonald.Symmetric

namespace BCMacdonald.Kernel

noncomputable section

variable {K : Type*} [Field K]

def geom (x : K) : PowerSeries K := PowerSeries.mk (fun n => x ^ n)

theorem geom_mul (x : K) :
    geom x * (1 - PowerSeries.C x * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [geom]
  | succ n =>
      rw [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
      simp [geom, pow_succ]

theorem geom_rescale (q x : K) :
    PowerSeries.rescale q (geom x) = geom (q * x) := by
  ext n
  simp [geom, PowerSeries.coeff_rescale, ← mul_pow]

def finiteGeom (q x : K) (m : ℕ) : PowerSeries K :=
  ∏ j ∈ Finset.range m, geom (q ^ j * x)

theorem finiteGeom_constant (q x : K) (m : ℕ) :
    PowerSeries.constantCoeff (finiteGeom q x m) = 1 := by
  simp [finiteGeom, geom]

end
end BCMacdonald.Kernel

/-! Formal q-shift equation for the finite-product coefficients of Φ.
This requires only 1−q^r ≠ 0 for positive r, so t=q^m is allowed. -/
namespace BCMacdonald.Kernel
open PowerSeries Symmetric
noncomputable section

variable {K : Type*} [Field K] {q t x : K}

def phi (q t x : K) : PowerSeries K := mk (fun n => x^n * phiCoeff q t n)

theorem coeff_phi (q t x : K) (n : ℕ) :
    coeff n (phi q t x) = x^n * phiCoeff q t n := coeff_mk _ _

theorem phi_constant (q t x : K) : constantCoeff (phi q t x) = 1 := by
  simp [phi, phiCoeff]

def Shift (q t x : K) (F : PowerSeries K) : Prop :=
  F * (1 - C x * X) = rescale q F * (1 - C (t*x) * X)

theorem coeff_step (F : PowerSeries K) (x : K) (n : ℕ) :
    coeff (n+1) (F * (1 - C x * X)) = coeff (n+1) F - coeff n F * x := by
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C]

theorem shift_iff (q t x : K) (F : PowerSeries K) :
    Shift q t x F ↔ ∀ n : ℕ, (1-q^(n+1)) * coeff (n+1) F =
      (1-t*q^n) * coeff n F * x := by
  unfold Shift
  constructor
  · intro hs n
    have e := congrArg (coeff (n+1)) hs
    rw [coeff_step, coeff_step, coeff_rescale, coeff_rescale] at e
    linear_combination e
  · intro recu
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
          coeff_rescale, pow_zero, one_mul]
    | succ n =>
      rw [coeff_step, coeff_step, coeff_rescale, coeff_rescale]
      linear_combination recu n

theorem phi_shift (hq : ∀ r : ℕ, 0 < r → 1 - q^r ≠ 0) (t x : K) :
    Shift q t x (phi q t x) := by
  apply (shift_iff ..).mpr
  intro n
  rw [coeff_phi, coeff_phi, phiCoeff, Finset.prod_range_succ, phiCoeff, pow_succ x]
  have e := div_mul_cancel₀ (1-t*q^n) (hq (n+1) (Nat.succ_pos n))
  linear_combination (x^n * x * ∏ i ∈ Finset.range n, (1-t*q^i)/(1-q^(i+1))) * e

theorem eq_phi (hq : ∀ r : ℕ, 0 < r → 1 - q^r ≠ 0) {F : PowerSeries K}
    (unit : constantCoeff F = 1) (hs : Shift q t x F) : F = phi q t x := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, unit, phi_constant]
  | succ n ih =>
    apply mul_left_cancel₀ (hq _ (Nat.succ_pos n))
    rw [(shift_iff ..).mp hs n, (shift_iff ..).mp (phi_shift hq t x) n, ih]

end
end BCMacdonald.Kernel

namespace BCMacdonald.Kernel

noncomputable section
variable {K : Type*} [Field K]

def euler (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun n => (n : K) * PowerSeries.coeff n f)

theorem coeff_euler (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (euler f) = (n : K) * PowerSeries.coeff n f := by
  simp [euler]

theorem euler_mul (f g : PowerSeries K) :
    euler (f*g) = euler f * g + f * euler g := by
  ext n
  rw [coeff_euler, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.mul_sum]
  simp_rw [coeff_euler]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [← hsum, Nat.cast_add]
  ring

end
end BCMacdonald.Kernel

/-! The Cauchy kernel as a formal power series in a degree marker.
No analytic convergence assumptions enter the convolution theorem. -/
namespace BCMacdonald.Kernel
open PowerSeries Symmetric Alphabet
noncomputable section

variable {K : Type*} [Field K]

/-- The coefficient of degree n is the dual row function g_n. -/
def series (q t : K) (z : ℕ → K) : PowerSeries K := mk (dualRow q t z)

/-- The Euler logarithmic derivative. The explicit zero is important for
the strictly lower-triangular recurrence used in uniqueness. -/
def driver (q t : K) (z : ℕ → K) : PowerSeries K :=
  mk (fun n => if n = 0 then 0 else Shifts.scale t q n * z (n-1))

theorem series_constant (q t : K) (z : ℕ → K) : constantCoeff (series q t z) = 1 := by
  rw [series, constantCoeff_mk, dualRow_base]

theorem driver_add (q t : K) (z w : ℕ → K) :
    driver q t (z+w) = driver q t z + driver q t w := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [driver, hn, mul_add]

theorem coeff_driver_mul (f : PowerSeries K) (q t : K) (z : ℕ → K) (n : ℕ) :
    coeff n (f * driver q t z) =
      ∑ i ∈ Finset.range n, coeff i f * (Shifts.scale t q (n-i) * z (n-i-1)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [driver, coeff_mk, Nat.sub_self, if_true, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_neg (Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)))]

variable [CharZero K]

theorem euler_series (q t : K) (z : ℕ → K) :
    euler (series q t z) = series q t z * driver q t z := by
  apply PowerSeries.ext
  intro n
  rw [coeff_euler, coeff_driver_mul]
  simp only [series, coeff_mk, dualRow_newton]

theorem unique (q t : K) (z : ℕ → K) (f : PowerSeries K) (c : constantCoeff f = 1)
    (diff : euler f = f * driver q t z) : f = series q t z := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        c, series_constant]
    have eq (g : PowerSeries K) (e : euler g = g * driver q t z) :=
      congrArg (coeff n) e
    have l := eq f diff
    have r := eq _ (euler_series q t z)
    rw [coeff_euler, coeff_driver_mul] at l r
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hn)
    rw [l, r]
    exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]

theorem series_zero (q t : K) : series q t 0 = 1 := by
  symm
  apply unique q t _ _ (map_one _)
  have hz : driver q t (0 : ℕ → K) = 0 := by
    ext n
    simp [driver]
  rw [hz, mul_zero]
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coeff_euler, coeff_one]

/-- Alphabet addition gives a product for arbitrary input sequences,
before specializing to any finite lists. -/
theorem series_add (q t : K) (z w : ℕ → K) :
    series q t (z+w) = series q t z * series q t w := by
  symm
  apply unique
  · rw [map_mul, series_constant, series_constant, one_mul]
  · rw [euler_mul, euler_series, euler_series, driver_add]
    ring

theorem dualRow_add (q t : K) (z w : ℕ → K) (n : ℕ) :
    dualRow q t (z+w) n =
      ∑ i ∈ Finset.range (n+1), dualRow q t z i * dualRow q t w (n-i) := by
  have eq := congrArg (coeff n) (series_add q t z w)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at eq
  simpa only [series, coeff_mk] using eq

end
end BCMacdonald.Kernel

namespace BCMacdonald.Kernel
open PowerSeries Symmetric Alphabet
noncomputable section

variable {K : Type*} [Field K] {q t : K}

def UnitsAt (q : K) : Prop := ∀ n : ℕ, 0 < n → 1 - q^n ≠ 0

theorem units_left (p : Parameters q t) : UnitsAt q := by
  intro r hr eq
  have e := p.separate (i := 0) (j := 0) (k := r) (l := 0)
    (by simpa using sub_eq_zero.mp eq)
  omega

theorem units_right (p : Parameters q t) : UnitsAt t :=
  fun _ hr => p.one_sub_pow hr

theorem UnitsAt.power (hq : UnitsAt q) {m : ℕ} (hm : 0 < m) : UnitsAt (q^m) := by
  intro n hn
  rw [← pow_mul]
  exact hq _ (Nat.mul_pos hm hn)

theorem finiteGeom_shift (q x : K) (m : ℕ) : Shift q (q^m) x (finiteGeom q x m) := by
  unfold Shift
  cases m with
  | zero => simp [finiteGeom]
  | succ m =>
    have last : rescale q (finiteGeom q x (m+1)) =
        rescale q (finiteGeom q x m) * geom (q^(m+1)*x) := by
      rw [finiteGeom, Finset.prod_range_succ, map_mul, geom_rescale, pow_succ', mul_assoc]
      rfl
    have first : finiteGeom q x (m+1) = rescale q (finiteGeom q x m) * geom x := by
      simp only [finiteGeom, Finset.prod_range_succ', map_prod, geom_rescale,
        pow_succ', mul_assoc, pow_zero, one_mul]
    rw [last, first, mul_assoc, geom_mul, mul_assoc, geom_mul]

theorem phi_specialize (hq : UnitsAt q) (m : ℕ) (x : K) :
    phi q (q^m) x = finiteGeom q x m :=
  (eq_phi hq (finiteGeom_constant q x m) (finiteGeom_shift q x m)).symm

variable [CharZero K]

theorem series_letter (hq : UnitsAt q) (ht : UnitsAt t) (x : K) :
    series q t (letter x) = phi q t x := by
  apply eq_phi hq (series_constant ..)
  apply (shift_iff ..).mpr
  intro n
  have h := qshift_of_units hq ht 0 x n
  simp only [zero_add] at h
  have scale (r : ℕ) : dualRow q t (letter (q*x)) r = q^r * dualRow q t (letter x) r := by
    rw [dualRow_letter_scale q t (q*x), dualRow_letter_scale q t x, mul_pow, mul_assoc]
  rw [scale, scale] at h
  simp only [series, coeff_mk]
  linear_combination -h

end
end BCMacdonald.Kernel

namespace BCMacdonald.Alphabet
noncomputable section

variable {K : Type*} [Field K]

def strictPairs : List K → List K
  | [] => []
  | x :: xs => xs.map (fun y => x*y) ++ strictPairs xs

def weakPairs : List K → List K
  | [] => []
  | x :: xs => (x :: xs).map (fun y => x*y) ++ weakPairs xs

theorem sums_append (U V : List K) : sums (U ++ V) = sums U + sums V := by
  funext i
  simp [sums, power_append]

theorem sums_scale (x : K) (V : List K) :
    sums (V.map (fun y => x*y)) = letter x * sums V := by
  induction V with
  | nil => simp [sums_nil]
  | cons y ys ih =>
      change sums ((x*y) :: ys.map (fun z => x*z)) = _
      rw [sums_cons, ih, sums_cons]
      funext i
      simp [Pi.add_apply, Pi.mul_apply, letter, mul_pow]
      ring

theorem sums_weak (U : List K) :
    sums (weakPairs U) = sums (strictPairs U) + sums (U.map (fun x => x^2)) := by
  induction U with
  | nil => simp [weakPairs, strictPairs, sums_nil]
  | cons x xs ih =>
      rw [weakPairs, strictPairs, sums_append, sums_append, ih]
      have hmap : (x :: xs).map (fun y => x*y) = [x^2] ++ xs.map (fun y => x*y) := by
        simp only [List.map_cons]
        congr 1
        ring
      rw [hmap, sums_append]
      funext i
      simp [sums_nil, sums_cons, List.map_cons, letter]
      ring

end
end BCMacdonald.Alphabet

namespace BCMacdonald.Kernel
open PowerSeries Symmetric Alphabet
noncomputable section

variable {K : Type*} [Field K] {q t : K}

def product (q t : K) (U : List K) : PowerSeries K := (U.map (phi q t)).prod

def strict (q t : K) (U : List K) := product q t (strictPairs U)
def weak (q t : K) (U : List K) := product q t (weakPairs U)

theorem square_letters (U : List K) (i : ℕ) :
    sums (U.map (fun x => x^2)) i = sums U (2*i+1) := by
  induction U with
  | nil => simp [sums_nil]
  | cons x U ih =>
    rw [List.map_cons, sums_cons, sums_cons, Pi.add_apply, Pi.add_apply, ih, letter,
      letter, ← pow_mul, show 2*(i+1) = 2*i+1+1 by omega]

theorem strict_power (U : List K) (i : ℕ) :
    2 * sums (strictPairs U) i = (sums U i)^2 - sums U (2*i+1) := by
  induction U with
  | nil => simp [strictPairs, sums_nil]
  | cons x U ih =>
    rw [strictPairs, sums_append, sums_scale, sums_cons, Pi.add_apply, Pi.mul_apply,
      Pi.add_apply, Pi.add_apply]
    have eq : letter x (2*i+1) = (letter x i)^2 := by
      rw [letter, letter, ← pow_mul, show (i+1)*2 = 2*i+1+1 by omega]
    rw [eq]
    linear_combination ih

theorem weak_power (U : List K) (i : ℕ) :
    2 * sums (weakPairs U) i = (sums U i)^2 + sums U (2*i+1) := by
  rw [sums_weak, Pi.add_apply, square_letters]
  linear_combination strict_power U i

variable [CharZero K]

theorem series_list (hq : UnitsAt q) (ht : UnitsAt t) (U : List K) :
    series q t (sums U) = product q t U := by
  induction U with
  | nil => rw [sums_nil, series_zero]; rfl
  | cons x U ih =>
    rw [sums_cons, series_add, ih, series_letter hq ht, mul_comm]
    rfl

end
end BCMacdonald.Kernel
