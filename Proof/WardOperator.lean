import Mathlib.Algebra.MonoidAlgebra.Lift
import Proof.PowerSums

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F κ : Type*} [Field F]

def boundaryNumer (q t : F) (e : ℕ) (x : F) :=
  if e = 0 then (1-t/x)*(1+1/x)*(1-q/x^2)
  else (1-t/x^2)*(1-q*t/x^2)

def fourNumer (a b c d x : F) :=
  (1-a/x)*(1-b/x)*(1-c/x)*(1-d/x)

variable [Fintype κ] [DecidableEq κ] [CharZero F] {a : κ × Bool → F} {t : F}

theorem correctedSum_test (L : PairData a t) (h : ℤ →₀ F) (q : F) (e r : ℕ)
    (f : MvPolynomial ℕ F)
    (hh : ∀ i, laurentAt h (a i) =
      boundaryNumer q t e (a i) * cancelPower q (a i) r * deletedTest a f i) :
    correctedSum (ps a) t (t ^ Fintype.card κ) h =
    (1-t) * (if e = 0 then testB a q t r (deletedTest a f)
             else testC a q t r (deletedTest a f)) := by
  split
  next he =>
    apply correctedSum_B L
    simpa only [boundaryNumer, if_pos he] using hh
  next he =>
    apply correctedSum_C L
    simpa only [boundaryNumer, if_neg he] using hh

end
end BCMacdonald.Ward

/-! Finite Laurent arithmetic for the cancelled Ward rows. Index k
in a test polynomial denotes p_(k+1), while p itself starts at p_1. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

section Laurent
variable {R : Type*} [CommRing R]

def lc : R →+* AddMonoidAlgebra R ℤ := AddMonoidAlgebra.singleZeroRingHom

def lp (k : ℤ) : AddMonoidAlgebra R ℤ := AddMonoidAlgebra.single k 1

theorem lp_mul (i j : ℤ) : (lp i : AddMonoidAlgebra R ℤ) * lp j = lp (i+j) := by
  simp [lp]

theorem lp_zero : (lp 0 : AddMonoidAlgebra R ℤ) = 1 := rfl

theorem lp_pow (k : ℤ) (n : ℕ) :
    (lp k : AddMonoidAlgebra R ℤ)^n = lp ((n:ℤ)*k) := by
  simp [lp, AddMonoidAlgebra.single_pow]

theorem lc_mul_lp (c : R) (k : ℤ) :
    lc c * lp k = AddMonoidAlgebra.single k c := by
  change AddMonoidAlgebra.single (0:ℤ) c * AddMonoidAlgebra.single k 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

def liftDeleted (p : ℕ → R) : MvPolynomial ℕ R →+* AddMonoidAlgebra R ℤ :=
  MvPolynomial.eval₂Hom lc fun k => lc (p (k+1)) - (lp 1)^(k+1) - (lp (-1))^(k+1)

def powerNumerL (q : R) (r : ℕ) : AddMonoidAlgebra R ℤ :=
  lp 1 * ∑ j ∈ range r, (lp 1)^j * (lc q * lp (-1))^(r-1-j)

def fourNumerL (a b c d : R) : AddMonoidAlgebra R ℤ :=
  (1-lc a*lp (-1))*(1-lc b*lp (-1))*(1-lc c*lp (-1))*(1-lc d*lp (-1))

def boundaryL (q t : R) (e : ℕ) : AddMonoidAlgebra R ℤ :=
  if e = 0 then (1-lc t*lp (-1))*(1+lp (-1))*(1-lc q*lp (-1)^2)
  else (1-lc t*lp (-1)^2)*(1-lc (q*t)*lp (-1)^2)

def testNumerL (p : ℕ → R) (b : AddMonoidAlgebra R ℤ) (q : R) (r : ℕ)
    (f : MvPolynomial ℕ R) := b * powerNumerL q r * liftDeleted p f

theorem powerNumerL_one (q : R) : powerNumerL q 1 = lp 1 := by
  simp [powerNumerL]

theorem fourNumerL_B {q : R} (t u : R) (hu : u^2 = q) :
    fourNumerL t (-1) u (-u) = boundaryL q t 0 := by
  rw [fourNumerL, boundaryL, if_pos rfl, ← hu]
  simp only [map_neg, map_one, map_pow]
  ring

theorem fourNumerL_C {q t : R} (u v : R) (hu : u^2 = t) (hv : v^2 = q*t) :
    fourNumerL u (-u) v (-v) = boundaryL q t 1 := by
  rw [fourNumerL, boundaryL, if_neg (by decide : (1:ℕ) ≠ 0), ← hv, ← hu]
  simp only [map_neg, map_pow]
  ring

end Laurent

variable {F : Type*} [Field F]

def modeMap (p : ℕ → F) (t T : F) : AddMonoidAlgebra F ℤ →+ F where
  toFun h := correctedSum p t T h
  map_zero' := by simp [correctedSum]
  map_add' _ _ := Finsupp.sum_add_index (fun _ _ => zero_mul _)
    (fun _ _ _ _ => add_mul _ _ _)

theorem modeMap_single (p : ℕ → F) (t T : F) (k : ℤ) (c : F) :
    modeMap p t T (AddMonoidAlgebra.single k c) = c * correctedMode p t T k := by
  change (Finsupp.single k c).sum (fun j v => v * correctedMode p t T j) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem modeMap_lp (p : ℕ → F) (t T : F) (k : ℤ) :
    modeMap p t T (lp k) = correctedMode p t T k := by
  rw [lp, modeMap_single, one_mul]

theorem modeMap_lc_mul (p : ℕ → F) (t T c : F) (h : AddMonoidAlgebra F ℤ) :
    modeMap p t T (lc c * h) = c * modeMap p t T h := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h g ih ig => rw [mul_add, map_add, ih, ig, map_add, mul_add]
  | single k v =>
    change modeMap p t T (AddMonoidAlgebra.single (0:ℤ) c *
      AddMonoidAlgebra.single k v) = c * modeMap p t T (AddMonoidAlgebra.single k v)
    rw [AddMonoidAlgebra.single_mul_single, zero_add, modeMap_single, modeMap_single, mul_assoc]

def wardRow (p : ℕ → F) (q t T : F) (b : AddMonoidAlgebra F ℤ) (r : ℕ)
    (f : MvPolynomial ℕ F) := modeMap p t T (testNumerL p b q r f)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F]

def poleFactor (q : F) : AddMonoidAlgebra F ℤ := 1 - lc q * lp (-1)^2

theorem poleFactor_ne (q : F) : poleFactor q ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  rw [lp_pow, lc_mul_lp] at he
  rw [AddMonoidAlgebra.one_def] at he
  have h0 := congrArg (fun u : AddMonoidAlgebra F ℤ => u 0) he
  norm_num [AddMonoidAlgebra.single_apply] at h0

theorem poleFactor_cancel (q : F) {u v : AddMonoidAlgebra F ℤ}
    (h : poleFactor q * u = poleFactor q * v) : u = v :=
  mul_left_cancel₀ (poleFactor_ne q) h

def shifted (p : ℕ → F) (z w : AddMonoidAlgebra F ℤ) :
    MvPolynomial ℕ F →+* AddMonoidAlgebra F ℤ :=
  eval₂Hom lc fun k => liftDeleted p (X k) + z^(k+1) + w^(k+1)

theorem shifted_X (p : ℕ → F) (z w : AddMonoidAlgebra F ℤ) (k : ℕ) :
    shifted p z w (X k) = liftDeleted p (X k) + z^(k+1) + w^(k+1) := by
  rw [shifted, eval₂Hom_X']

theorem shifted_back (p : ℕ → F) (f : MvPolynomial ℕ F) :
    shifted p (lp 1) (lp (-1)) f = lc (eval (fun k => p (k+1)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [shifted, eval₂Hom_C, eval_C]
  | add f g hf hg => rw [map_add, hf, hg, map_add, map_add]
  | mul_X f k hf =>
    rw [map_mul, hf, shifted_X, liftDeleted, eval₂Hom_X', map_mul, eval_X, map_mul]
    ring

def shiftDiff (q : F) (p : ℕ → F) (f : MvPolynomial ℕ F) :=
  shifted p (lc q * lp (-1)) (lc q⁻¹ * lp 1) f - lc (eval (fun k => p (k+1)) f)

def rowPart (q : F) (p : ℕ → F) (u : ℕ × MvPolynomial ℕ F) :=
  powerNumerL q (u.1+1) * liftDeleted p u.2

def InRows (q : F) (h : (ℕ → F) → AddMonoidAlgebra F ℤ) : Prop :=
  ∃ l : List (ℕ × MvPolynomial ℕ F), ∀ p,
    h p = poleFactor q * (l.map (rowPart q p)).sum

theorem lp_pair : (lp 1 : AddMonoidAlgebra F ℤ) * lp (-1) = 1 := by
  rw [lp_mul, add_neg_cancel, lp_zero]

theorem shifted_pair {q : F} (hq : q ≠ 0) :
    lc q * lp (-1) * (lc q⁻¹ * lp 1) = 1 := by
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hq, map_one,
      mul_comm (lp (-1)), lp_pair, one_mul]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F : Type*} [Field F]

theorem powerNumerL_cancel (q : F) (r : ℕ) :
    (1-lc q*lp (-1)^2) * powerNumerL q r =
      lp 1 ^ r - (lc q * lp (-1)) ^ r := by
  rw [powerNumerL]
  have hpow : (lp (-1) : AddMonoidAlgebra F ℤ)^2 * lp 1 = lp (-1) := by
    rw [lp_pow, lp_mul]
    norm_num
  have hfactor : (1-lc q*lp (-1)^2) * lp 1 = lp 1 - lc q * lp (-1) := by
    calc
      (1-lc q*lp (-1)^2) * lp 1 = lp 1 - (lc q * lp (-1)^2) * lp 1 := by ring
      _ = lp 1 - lc q * lp (-1) := by rw [mul_assoc, hpow]
  calc
    (1-lc q*lp (-1)^2) * (lp 1 * ∑ j ∈ range r, lp 1 ^ j * (lc q * lp (-1)) ^ (r-1-j)) =
        (lp 1-lc q*lp (-1)) * ∑ j ∈ range r, lp 1 ^ j * (lc q * lp (-1)) ^ (r-1-j) := by
          rw [← mul_assoc, hfactor]
    _ = lp 1 ^ r - (lc q * lp (-1)) ^ r := by
      rw [mul_comm]
      exact geom_sum₂_mul _ _ _

theorem powerNumerL_inverse (q : F) (hq : q ≠ 0) (r : ℕ) :
    (1-lc q*lp (-1)^2) * (lc (q⁻¹)^r * powerNumerL q r) =
      (lc q⁻¹ * lp 1)^r - lp (-1)^r := by
  have hunit : lc (q⁻¹) * lc q = (1 : AddMonoidAlgebra F ℤ) := by
    rw [← map_mul]
    rw [inv_mul_cancel₀ hq]
    rfl
  have hprod : lc (q⁻¹) * (lc q * lp (-1)) = lp (-1) := by
    rw [← mul_assoc, hunit, one_mul]
  calc
    (1-lc q*lp (-1)^2) * (lc (q⁻¹)^r * powerNumerL q r) =
        lc (q⁻¹)^r * ((1-lc q*lp (-1)^2) * powerNumerL q r) := by ring
    _ = lc (q⁻¹)^r * (lp 1 ^ r - (lc q * lp (-1)) ^ r) := by rw [powerNumerL_cancel]
    _ = (lc q⁻¹ * lp 1)^r - lp (-1)^r := by
      rw [mul_sub, ← mul_pow, ← mul_pow]
      rw [hprod]

end
end BCMacdonald.Ward

/-! A finite combination uniform in the power sums p. Expanding one
generator at a time avoids choosing an ordering of Laurent monomials. -/
namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q : F}

variable {E : Type*} [Field E] (φ : E →+* F) {u : E}

/-- Keep the coefficients of the tests in the original scalar field. -/
def InRowsOver (q : F) (h : (ℕ → F) → AddMonoidAlgebra F ℤ) : Prop :=
  ∃ l : List (ℕ × MvPolynomial ℕ E), ∀ p,
    h p = poleFactor q *
      (l.map fun v => rowPart q p (v.1, MvPolynomial.map φ v.2)).sum

theorem InRowsOver.add {φ : E →+* F} {h g : (ℕ → F) → AddMonoidAlgebra F ℤ}
    (hh : InRowsOver φ q h) (hg : InRowsOver φ q g) :
    InRowsOver φ q (fun p => h p + g p) := by
  obtain ⟨l,hl⟩ := hh
  obtain ⟨m,hm⟩ := hg
  exact ⟨l ++ m, fun p => by simp only [List.map_append, List.sum_append, mul_add, hl, hm]⟩

def pairDiff (q : F) (i j : ℕ) :=
  (lc q * lp (-1))^i * (lc q⁻¹ * lp 1)^j - (lp 1)^i * (lp (-1))^j

theorem pairDiff_rows (hφ : φ u = q) (hq : q ≠ 0) (i j : ℕ) (g : MvPolynomial ℕ E) :
    InRowsOver φ q (fun p => pairDiff q i j * liftDeleted p (MvPolynomial.map φ g)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨[], fun p => by simp [pairDiff]⟩
    | succ j =>
      refine ⟨[(j, C ((u⁻¹)^(j+1)) * g)], fun p => ?_⟩
      simp only [pairDiff, pow_zero, one_mul, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, rowPart, map_mul, liftDeleted, eval₂Hom_C, poleFactor,
        MvPolynomial.map_C, map_pow φ, map_inv₀, hφ]
      rw [← powerNumerL_inverse q hq, map_pow lc]
      ring
  | succ i ih =>
    cases j with
    | zero =>
      refine ⟨[(i, -g)], fun p => ?_⟩
      simp only [pairDiff, pow_zero, mul_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, rowPart, map_neg, poleFactor]
      rw [← neg_sub ((lp 1 : AddMonoidAlgebra F ℤ)^(i+1)), ← powerNumerL_cancel q]
      ring
    | succ j =>
      have h : pairDiff q (i+1) (j+1) = pairDiff q i j := by
        simp only [pairDiff, pow_succ]
        rw [mul_mul_mul_comm, shifted_pair hq, mul_one, mul_mul_mul_comm (lp 1^i),
          lp_pair, mul_one]
      rw [h]
      exact ih j

def weightedDiff (q : F) (f g : MvPolynomial ℕ F) (i j : ℕ) (p : ℕ → F) :=
  (shifted p (lc q * lp (-1)) (lc q⁻¹ * lp 1) f *
    (lc q * lp (-1))^i * (lc q⁻¹ * lp 1)^j -
   shifted p (lp 1) (lp (-1)) f * lp 1^i * lp (-1)^j) * liftDeleted p g

def overDiff (q : F) (f g : MvPolynomial ℕ E) (i j : ℕ) :=
  weightedDiff q (MvPolynomial.map φ f) (MvPolynomial.map φ g) i j

theorem weightedDiff_rows (hφ : φ u = q) (hq : q ≠ 0) (f g : MvPolynomial ℕ E) (i j : ℕ) :
    InRowsOver φ q (overDiff φ q f g i j) := by
  induction f using MvPolynomial.induction_on generalizing g i j with
  | C a =>
    have h : overDiff φ q (C a) g i j =
        fun p => pairDiff q i j * liftDeleted p (MvPolynomial.map φ (C a * g)) := by
      funext p
      simp only [overDiff, MvPolynomial.map_C, weightedDiff, shifted, pairDiff, map_mul, liftDeleted, eval₂Hom_C]
      ring
    rw [h]
    exact pairDiff_rows φ hφ hq i j _
  | add f f' hf hf' =>
    have h : overDiff φ q (f+f') g i j =
        fun p => overDiff φ q f g i j p + overDiff φ q f' g i j p := by
      funext p
      simp only [overDiff, weightedDiff, map_add]
      ring
    rw [h]
    exact (hf g i j).add (hf' g i j)
  | mul_X f k hf =>
    have h : overDiff φ q (f*X k) g i j =
        fun p => overDiff φ q f (X k * g) i j p +
                 overDiff φ q f g (i+(k+1)) j p +
                 overDiff φ q f g i (j+(k+1)) p := by
      funext p
      simp only [overDiff, MvPolynomial.map_X, weightedDiff, map_mul, shifted_X, pow_add]
      ring
    rw [h]
    exact ((hf _ i j).add (hf g _ j)).add (hf g i _)

theorem shiftDiff_rows_over (hφ : φ u = q) (hq : q ≠ 0) (f : MvPolynomial ℕ E) :
    InRowsOver φ q (fun p => shiftDiff q p (MvPolynomial.map φ f)) := by
  have he : overDiff φ q f 1 0 0 = fun p => shiftDiff q p (MvPolynomial.map φ f) := by
    funext p
    simp [overDiff, weightedDiff, shifted_back, shiftDiff]
  rw [← he]
  exact weightedDiff_rows φ hφ hq _ _ _ _

theorem shiftDiff_rows (hq : q ≠ 0) (f : MvPolynomial ℕ F) :
    InRows q (fun p => shiftDiff q p f) := by
  obtain ⟨l,hl⟩ := shiftDiff_rows_over (RingHom.id F) (u := q) rfl hq f
  refine ⟨l, fun p => ?_⟩
  simpa only [MvPolynomial.map_id, RingHom.id_apply, Prod.mk.eta] using hl p

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F : Type*} [Field F] {q : F}

def differenceNumer (hq : q ≠ 0) (p : ℕ → F) (f : MvPolynomial ℕ F) :=
  ((shiftDiff_rows hq f).choose.map (rowPart q p)).sum

theorem differenceNumer_spec (hq : q ≠ 0) (p : ℕ → F) (f : MvPolynomial ℕ F) :
    poleFactor q * differenceNumer hq p f = shiftDiff q p f :=
  ((shiftDiff_rows hq f).choose_spec p).symm

theorem differenceNumer_unique (hq : q ≠ 0) (p : ℕ → F) (f : MvPolynomial ℕ F)
    {h : AddMonoidAlgebra F ℤ} (he : poleFactor q * h = shiftDiff q p f) :
    differenceNumer hq p f = h :=
  poleFactor_cancel q ((differenceNumer_spec hq p f).trans he.symm)

def wardD (hq : q ≠ 0) (p : ℕ → F) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (f : MvPolynomial ℕ F) :=
  modeMap p t T (b * differenceNumer hq p f)

theorem wardD_rows (hq : q ≠ 0) (f : MvPolynomial ℕ F) :
    ∃ l : List (ℕ × MvPolynomial ℕ F), ∀ p t T b,
      wardD hq p t T b f =
        (l.map fun u => wardRow p q t T b (u.1+1) u.2).sum := by
  refine ⟨(shiftDiff_rows hq f).choose, fun p t T b => ?_⟩
  unfold wardD differenceNumer
  generalize (shiftDiff_rows hq f).choose = l
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, map_add, ih]
    rw [rowPart, ← mul_assoc]
    rfl

theorem wardD_add (hq : q ≠ 0) (p : ℕ → F) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (f g : MvPolynomial ℕ F) :
    wardD hq p t T b (f+g) = wardD hq p t T b f + wardD hq p t T b g := by
  have he : differenceNumer hq p (f+g) = differenceNumer hq p f + differenceNumer hq p g := by
    apply differenceNumer_unique
    rw [mul_add, differenceNumer_spec, differenceNumer_spec]
    simp only [shiftDiff, map_add]
    ring
  rw [wardD, he, mul_add, map_add]
  rfl

theorem wardD_C (hq : q ≠ 0) (p : ℕ → F) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (c : F) : wardD hq p t T b (C c) = 0 := by
  have he : differenceNumer hq p (C c) = 0 := by
    apply differenceNumer_unique
    rw [mul_zero, shiftDiff, shifted, eval₂Hom_C, eval_C, sub_self]
  rw [wardD, he, mul_zero, map_zero]

theorem wardD_scale (hq : q ≠ 0) (p : ℕ → F) (t T : F) (b : AddMonoidAlgebra F ℤ)
    (c : F) (f : MvPolynomial ℕ F) :
    wardD hq p t T b (C c * f) = c * wardD hq p t T b f := by
  have he : differenceNumer hq p (C c * f) = lc c * differenceNumer hq p f := by
    apply differenceNumer_unique
    rw [mul_left_comm, differenceNumer_spec]
    simp only [shiftDiff, shifted, map_mul, eval₂Hom_C, eval_C, mul_sub]
  rw [wardD, he, mul_left_comm, modeMap_lc_mul]
  rfl

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
noncomputable section

def laurentHom {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    AddMonoidAlgebra F ℤ →+* F :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _)
    { toFun := fun k : Multiplicative ℤ => x ^ k.toAdd
      map_one' := zpow_zero x
      map_mul' := fun _ _ => zpow_add₀ hx _ _ }
    (fun _ _ => Commute.all _ _)

theorem laurentHom_apply {F : Type*} [Field F] (x : F) (hx : x ≠ 0)
    (h : AddMonoidAlgebra F ℤ) : laurentHom x hx h = laurentAt h x := by
  classical
  change Finsupp.liftAddHom (fun k : ℤ => AddMonoidHom.mulRight (x ^ k)) h = _
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem laurentHom_single {F : Type*} [Field F] (x : F) (hx : x ≠ 0)
    (k : ℤ) (c : F) :
    laurentHom x hx (AddMonoidAlgebra.single k c) = c * x ^ k := by
  rw [laurentHom, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

end
end BCMacdonald.Ward

/-! Equations (5) and (6) at every finite paired alphabet, with the
deleted-pair multiplier built in and no extension by square roots. -/
namespace BCMacdonald.Ward
open Finset MvPolynomial
noncomputable section

variable {F κ : Type*} [Field F]

theorem laurentHom_lc (x : F) (hx : x ≠ 0) (c : F) :
    laurentHom x hx (lc c) = c := by
  change laurentHom x hx (AddMonoidAlgebra.single (0:ℤ) c) = c
  rw [laurentHom_single, zpow_zero, mul_one]

theorem laurentHom_lp (x : F) (hx : x ≠ 0) (k : ℤ) :
    laurentHom x hx (lp k) = x^k := by
  rw [lp, laurentHom_single, one_mul]

theorem laurentHom_deleted (x : F) (hx : x ≠ 0) (p : ℕ → F) (f : MvPolynomial ℕ F) :
    laurentHom x hx (liftDeleted p f) = eval (deletePair (fun k => p (k+1)) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [liftDeleted, eval₂Hom_C, laurentHom_lc, eval_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f k hf =>
    rw [map_mul, map_mul, hf, map_mul, eval_X]
    simp [liftDeleted, eval₂Hom, laurentHom_lc, laurentHom_lp, deletePair]

theorem laurentHom_power (x : F) (hx : x ≠ 0) (q : F) (r : ℕ) :
    laurentHom x hx (powerNumerL q r) = cancelPower q x r := by
  simp only [powerNumerL, map_mul, map_sum, map_pow, laurentHom_lp, laurentHom_lc,
    zpow_one, zpow_neg, cancelPower]

theorem laurentHom_four (x : F) (hx : x ≠ 0) (a b c d : F) :
    laurentHom x hx (fourNumerL a b c d) = fourNumer a b c d x := by
  simp [fourNumerL, laurentHom_lc, laurentHom_lp, fourNumer, div_eq_mul_inv]

theorem laurentHom_boundary (x : F) (hx : x ≠ 0) (q t : F) (e : ℕ) :
    laurentHom x hx (boundaryL q t e) = boundaryNumer q t e x := by
  unfold boundaryL boundaryNumer
  split <;> simp [laurentHom_lc, laurentHom_lp, div_eq_mul_inv]

variable [Fintype κ]

theorem ps_pairPowers (a : κ × Bool → F) :
    (fun k => ps a (k+1)) = pairPowers univ a := by
  funext k
  simp [ps, pairPowers, Fintype.sum_prod_type, add_comm]

variable {a : κ × Bool → F} {t : F}

theorem laurentAt_testNumerL (L : PairData a t) (b : AddMonoidAlgebra F ℤ)
    (q : F) (r : ℕ) (f : MvPolynomial ℕ F) (i : κ × Bool) :
    laurentAt (testNumerL (ps a) b q r f) (a i) =
      laurentHom (a i) (pair_ne_zero a L.pair i) b *
        cancelPower q (a i) r * deletedTest a f i := by
  rw [← laurentHom_apply _ (pair_ne_zero a L.pair i), testNumerL, map_mul, map_mul,
      laurentHom_power, laurentHom_deleted, ps_pairPowers, deletedTest]

variable [DecidableEq κ] [CharZero F]

theorem wardRow_four_finite (L : PairData a t) (q b₀ b₁ b₂ b₃ : F)
    (r : ℕ) (f : MvPolynomial ℕ F) :
    wardRow (ps a) q t (t ^ Fintype.card κ) (fourNumerL b₀ b₁ b₂ b₃) r f =
    (1-t) * ∑ i, fourNumer b₀ b₁ b₂ b₃ (a i) * cancelPower q (a i) r *
      deletedTest a f i * (a i)^2 / ((a i)^2-t) * weight univ a t i := by
  refine (correctedSum_eq L (testNumerL (ps a) (fourNumerL b₀ b₁ b₂ b₃) q r f)).trans ?_
  simp only [laurentAt_testNumerL L, laurentHom_four]

theorem wardRow_boundary (L : PairData a t) (q : F) (e r : ℕ) (f : MvPolynomial ℕ F) :
    wardRow (ps a) q t (t ^ Fintype.card κ) (boundaryL q t e) r f =
    (1-t) * (if e = 0 then testB a q t r (deletedTest a f)
             else testC a q t r (deletedTest a f)) := by
  refine correctedSum_test L (testNumerL (ps a) (boundaryL q t e) q r f) q e r f (fun i => ?_)
  rw [laurentAt_testNumerL L, laurentHom_boundary]

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward.LevelScalars
open Finset MvPolynomial Kernel.Formal
noncomputable section

variable {n m : ℕ} {F : Type*} [Field F] (A : LevelScalars n F)

theorem wardRow_powerTest (hn : 0 < n) (hm : 0 < m) (e r : ℕ) (f : MvPolynomial ℕ F) :
    wardRow (ps (coords n)) (Q n) (Q n ^ m) ((Q n ^ m)^n)
      (boundaryL (Q n) (Q n ^ m) e) r (MvPolynomial.map A.torusMap f) =
    (1-Q n ^ m) * A.powerTest m e r f := by
  letI := char_zero n
  simpa only [Fintype.card_fin, powerTest] using wardRow_boundary (coords_data n m hn hm)
    (Q n) e r (MvPolynomial.map A.torusMap f)

end
end BCMacdonald.Ward.LevelScalars

namespace BCMacdonald.Ward
open MvPolynomial Kernel.Formal
noncomputable section

variable {F E : Type*} [Field F] [Field E] {q : F} {u : E}

theorem wardD_rows_over (φ : E →+* F) (hφ : φ u = q) (hq : q ≠ 0) (f : MvPolynomial ℕ E) :
    ∃ l : List (ℕ × MvPolynomial ℕ E), ∀ p t T b,
      wardD hq p t T b (MvPolynomial.map φ f) =
        (l.map fun v => wardRow p q t T b (v.1+1) (MvPolynomial.map φ v.2)).sum := by
  obtain ⟨l,hl⟩ := shiftDiff_rows_over φ hφ hq f
  refine ⟨l, fun p t T b => ?_⟩
  rw [wardD, differenceNumer_unique hq p _ (hl p).symm]
  clear hl
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, map_add, ih]
    rw [rowPart, ← mul_assoc]
    rfl

namespace LevelScalars
variable {n m e : ℕ} (A : LevelScalars n E)

theorem wardRow_zero (hn : 0 < n) (hm : 0 < m) (he : e = 0 ∨ e = 1)
    (r : ℕ) (f : MvPolynomial ℕ E) :
    ClearedCT (embed (base n (1+e) m) *
      wardRow (ps (coords n)) (Q n) (Q n ^ m) ((Q n ^ m)^n)
        (boundaryL (Q n) (Q n ^ m) e) r (MvPolynomial.map A.torusMap f)) 0 := by
  rw [A.wardRow_powerTest hn hm, mul_left_comm]
  have h := (A.powerTest_zero hm he r f).mul_scalar (A.matched (1 - A.q ^ m))
  simpa only [map_sub, map_pow, map_one, A.q_eq, mul_zero] using h

end LevelScalars
end
end BCMacdonald.Ward

/-! Polynomial dependence for the operator. With q,t fixed the coefficient
recurrences only divide by scalars, never by any input power sum, boundary
letter or rank parameter. We work in an arbitrary algebra of functions. -/
namespace BCMacdonald.Ward
open Finset
noncomputable section

variable {F I : Type*} [Field F] {S : Subalgebra F (I → F)}

theorem family_const (S : Subalgebra F (I → F)) (a : F) :
    (fun _ : I => a) ∈ S := S.algebraMap_mem a

theorem family_sum {J : Type*} (s : Finset J) {g : J → I → F}
    (h : ∀ j ∈ s, g j ∈ S) : (fun i => ∑ j ∈ s, g j i) ∈ S := by
  have he : (fun i => ∑ j ∈ s, g j i) = ∑ j ∈ s, g j := by
    funext i
    rw [sum_apply]
  rw [he]
  exact sum_mem h

variable {p : I → ℕ → F} {T : I → F}

theorem family_signedE (hp : ∀ k, (fun i => p i k) ∈ S) (d : ℕ) :
    (fun i => signedE (p i) d) ∈ S := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    conv => rhs; intro i; rw [signedE]
    by_cases hd : d = 0
    · simp only [if_pos hd]
      exact S.one_mem
    simp only [if_neg hd, div_eq_mul_inv]
    refine S.mul_mem (S.neg_mem (family_sum (range d) ?_)) (family_const S _)
    intro k hk
    simp only [dif_pos (mem_range.mp hk)]
    exact S.mul_mem (ih k (mem_range.mp hk)) (hp _)

theorem family_positiveW (hp : ∀ k, (fun i => p i k) ∈ S) (t : F) (d : ℕ) :
    (fun i => positiveW (p i) t d) ∈ S := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    conv => rhs; intro i; rw [positiveW, div_eq_mul_inv]
    refine S.sub_mem (S.mul_mem (S.mul_mem (family_const S _) (family_signedE hp d))
      (family_const S _)) (family_sum (range d) ?_)
    intro k hk
    by_cases h : 0 < k ∧ k < d
    · simp only [dif_pos h]
      exact S.mul_mem (family_signedE hp k) (ih (d-k) (by omega))
    · simp only [dif_neg h]
      exact S.zero_mem

theorem family_spectrum (hp : ∀ k, (fun i => p i k) ∈ S) (hT : T ∈ S) (t : F) (k : ℤ) :
    (fun i => spectrum (p i) t (T i) k) ∈ S := by
  cases k with
  | ofNat k =>
    cases k with
    | zero =>
      simp only [spectrum, div_eq_mul_inv]
      exact S.mul_mem (S.sub_mem S.one_mem (S.pow_mem hT 2)) (family_const S _)
    | succ k => exact family_positiveW hp t (k+1)
  | negSucc k =>
    simp only [spectrum, div_eq_mul_inv]
    exact S.mul_mem (S.mul_mem (S.pow_mem hT 2) (family_const S _)) (family_positiveW hp _ _)

theorem family_correctedMode (hp : ∀ k, (fun i => p i k) ∈ S) (hT : T ∈ S) (t : F) (k : ℤ) :
    (fun i => correctedMode (p i) t (T i) k) ∈ S := by
  simp only [correctedMode, shortSpectrum, add_sub_cancel_left]
  cases k+1 with
  | ofNat j =>
    induction j using Nat.twoStepInduction with
    | zero => exact S.zero_mem
    | one => exact S.sub_mem S.one_mem hT
    | more j h _ =>
      exact S.add_mem (S.mul_mem (family_const S t) h)
        (S.mul_mem (family_const S (1-t)) (family_spectrum hp hT t (j+1)))
  | negSucc j =>
    suffices ∀ d, (fun i => down (spectrum (p i) t (T i)) t (T i) d) ∈ S from this (j+1)
    intro d
    induction d using Nat.twoStepInduction with
    | zero => exact S.zero_mem
    | one =>
      simp only [down, div_eq_mul_inv]
      exact S.mul_mem (S.sub_mem (S.sub_mem S.one_mem hT)
        (S.mul_mem (family_const S (1-t)) (family_spectrum hp hT t 0))) (family_const S t⁻¹)
    | more j h _ =>
      conv => rhs; intro i; rw [down, div_eq_mul_inv]
      exact S.mul_mem (S.sub_mem h (S.mul_mem (family_const S (1-t))
        (family_spectrum hp hT t (-(j+1))))) (family_const S t⁻¹)

end
end BCMacdonald.Ward

namespace BCMacdonald.Ward
open MvPolynomial
noncomputable section

variable {F I : Type*} [Field F]

/-- A uniformly finite Laurent sum with coefficients in S. -/
inductive FiniteModes (S : Subalgebra F (I → F)) : (I → AddMonoidAlgebra F ℤ) → Prop
  | term (k : ℤ) {u : I → F} (hu : u ∈ S) : FiniteModes S (fun i => lc (u i) * lp k)
  | add {f g} : FiniteModes S f → FiniteModes S g → FiniteModes S (fun i => f i + g i)

variable {S : Subalgebra F (I → F)} {f g : I → AddMonoidAlgebra F ℤ}

theorem FiniteModes.mul (hf : FiniteModes S f) (hg : FiniteModes S g) :
    FiniteModes S (fun i => f i * g i) := by
  induction hf with
  | term k hu =>
    induction hg with
    | term j hv =>
      simp only [mul_mul_mul_comm (lc _) (lp k) (lc _), lp_mul, ← map_mul]
      exact .term _ (S.mul_mem hu hv)
    | add _ _ h h' =>
      simp only [mul_add]
      exact h.add h'
  | add _ _ h h' =>
    simp only [add_mul]
    exact h.add h'

theorem FiniteModes.scalar {u : I → F} (hu : u ∈ S) :
    FiniteModes S (fun i => lc (u i)) := by
  simpa only [lp_zero, mul_one] using FiniteModes.term 0 hu

theorem FiniteModes.const (S : Subalgebra F (I → F)) (a : AddMonoidAlgebra F ℤ) :
    FiniteModes S (fun _ => a) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using FiniteModes.scalar (family_const S 0)
  | add _ _ h h' => exact h.add h'
  | single k c =>
    simpa only [lc_mul_lp] using FiniteModes.term k (family_const S c)

theorem FiniteModes.sub (hf : FiniteModes S f) (hg : FiniteModes S g) :
    FiniteModes S (fun i => f i - g i) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.add ((FiniteModes.const S (-1)).mul hg)

variable {p : I → ℕ → F} {T a b c d : I → F}

theorem finiteModes_deleted (hp : ∀ k, (fun i => p i k) ∈ S) (z : MvPolynomial ℕ F) :
    FiniteModes S (fun i => liftDeleted (p i) z) := by
  induction z using MvPolynomial.induction_on with
  | C a =>
    simp only [liftDeleted, eval₂Hom_C]
    exact .const S _
  | add z w hz hw =>
    simp only [map_add]
    exact hz.add hw
  | mul_X z k hz =>
    simp only [map_mul]
    apply hz.mul
    simp only [liftDeleted, eval₂Hom_X']
    exact ((FiniteModes.scalar (hp (k+1))).sub (.const S _)).sub (.const S _)

theorem finiteModes_four (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    FiniteModes S (fun i => fourNumerL (a i) (b i) (c i) (d i)) := by
  have H {u : I → F} (h : u ∈ S) :
      FiniteModes S (fun i => 1-lc (u i)*lp (-1)) :=
    (FiniteModes.const S 1).sub (.term _ h)
  exact (((H ha).mul (H hb)).mul (H hc)).mul (H hd)

theorem family_modeMap (hp : ∀ k, (fun i => p i k) ∈ S) (hT : T ∈ S) (t : F)
    (hf : FiniteModes S f) : (fun i => modeMap (p i) t (T i) (f i)) ∈ S := by
  induction hf with
  | term k hu =>
    simp only [modeMap_lc_mul, modeMap_lp]
    exact S.mul_mem hu (family_correctedMode hp hT t k)
  | add _ _ h h' =>
    simp only [map_add]
    exact S.add_mem h h'

theorem family_wardRow (hp : ∀ k, (fun i => p i k) ∈ S) (hT : T ∈ S)
    (hf : FiniteModes S f) (q t : F) (r : ℕ) (z : MvPolynomial ℕ F) :
    (fun i => wardRow (p i) q t (T i) (f i) r z) ∈ S :=
  family_modeMap hp hT t ((hf.mul (.const S (powerNumerL q r))).mul (finiteModes_deleted hp z))

theorem family_wardD (hp : ∀ k, (fun i => p i k) ∈ S) (hT : T ∈ S)
    (hf : FiniteModes S f) {q : F} (hq : q ≠ 0) (t : F) (z : MvPolynomial ℕ F) :
    (fun i => wardD hq (p i) t (T i) (f i) z) ∈ S := by
  obtain ⟨l,hl⟩ := wardD_rows hq z
  simp only [hl]
  clear hl
  induction l with
  | nil => exact S.zero_mem
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact S.add_mem (family_wardRow hp hT hf q t (u.1+1) u.2) ih

end
end BCMacdonald.Ward
