import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace BCMacdonald.Pole
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def diag (p : K[X][X]) : K[X] := p.eval X
def vertical (p : K[X][X]) : K[X] := p.eval 1
def horizontal (p : K[X][X]) : K[X] := p.map (evalRingHom 1)

theorem at_one (p : K[X][X]) :
    (diag p).eval 1 = (vertical p).eval 1 ∧
    (horizontal p).eval 1 = (vertical p).eval 1 := by
  let f : K[X] →+* K := evalRingHom 1
  have e : (horizontal p).eval 1 = (vertical p).eval 1 := by
    simpa only [map_one] using (eval_map_apply (p := p) f 1)
  have g : (horizontal p).eval 1 = (diag p).eval 1 := by
    have a : f X = 1 := eval_X
    simpa only [a] using (eval_map_apply (p := p) f X)
  exact ⟨g.symm.trans e,e⟩

/-- Subtracting the two restrictions leaves a mixed difference
with a double zero when restricted to the diagonal. -/
theorem mixed (p : K[X][X]) :
    ∃ r : K[X], diag p = vertical p + horizontal p -
      C ((vertical p).eval 1) + (X-1)^2 * r := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := 1)
  have e : (X - C 1) ∣ diag q - horizontal q := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot, eval_sub, (at_one q).1, (at_one q).2, sub_self]
  obtain ⟨r, hr⟩ := e
  rw [map_one] at hr
  have d : diag p - vertical p = (X-1) * diag q := by
    have h := congrArg (eval X) hq
    simpa only [eval_sub, eval_C, eval_mul, eval_X] using h
  have a : horizontal p - C ((vertical p).eval 1) = (X-1) * horizontal q := by
    have h := congrArg (Polynomial.map (evalRingHom (1 : K))) hq
    simpa only [Polynomial.map_sub, map_C, Polynomial.map_mul, map_X, _root_.map_one,
      Polynomial.map_one] using h
  refine ⟨r, ?_⟩
  rw [sub_eq_iff_eq_add.mp d, sub_eq_iff_eq_add.mp a, sub_eq_iff_eq_add.mp hr]
  ring

/-- A fraction admits a regular presentation with the stated value.
The denominator in the original presentation may vanish at one. -/
def Value (p d : K[X]) (a : K) : Prop :=
  ∃ u v : K[X], v.eval 1 ≠ 0 ∧ p*v = u*d ∧ u.eval 1 = a * v.eval 1

theorem restrict {p d : K[X]} {a : K} (h : Value p ((1-X)*d) a) :
    ∃ u : K[X], p = (1-X)*u ∧ u.eval 1 = a*d.eval 1 := by
  obtain ⟨f,g,hg,e,ef⟩ := h
  have ep : p.eval 1 = 0 := by
    have b := congrArg (eval (1 : K)) e
    simp only [eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul, mul_zero] at b
    exact (mul_eq_zero.mp b).resolve_right hg
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot 1 from ep)
  rw [map_one] at hu
  have eq : p = (1-X)*(-u) := by rw [hu]; ring
  refine ⟨-u, eq, ?_⟩
  have ne : (1-X : K[X]) ≠ 0 := by
    have hx := X_sub_C_ne_zero (1 : K)
    rw [map_one] at hx
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hx))
  have red : -u*g = f*d := by
    apply mul_left_cancel₀ ne
    rw [← mul_assoc, ← eq, e]
    ring
  have b := congrArg (eval (1 : K)) red
  rw [eval_mul, eval_mul, ef] at b
  apply mul_right_cancel₀ hg
  rw [b]
  ring

/-- The diagonal has a regular presentation with the average of the
two transverse values. The all-zero case is used in Lemma 5. -/
theorem diagonal_value [NeZero (2 : K)] (p d : K[X][X]) {a b : K}
    (hd : (vertical d).eval 1 ≠ 0)
    (hx : Value (vertical p) ((1-X)*vertical d) a)
    (hy : Value (horizontal p) ((1-X)*horizontal d) b) :
    Value (diag p) ((1-X^2)*diag d) ((a+b)/2) := by
  obtain ⟨u,hu,eu⟩ := restrict hx
  obtain ⟨v,hv,ev⟩ := restrict hy
  obtain ⟨r,hr⟩ := mixed p
  have e : (vertical p).eval 1 = 0 := by rw [hu]; simp
  rw [e, map_zero, hu, hv] at hr
  have hn : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨u + v + (1-X)*r, (1+X)*diag d, ?_, ?_, ?_⟩
  · rw [eval_mul, (at_one d).1, eval_add, eval_one, eval_X, one_add_one_eq_two]
    exact mul_ne_zero hn hd
  · rw [hr]; ring
  · simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul,
      add_zero, eu, ev, (at_one d).1, (at_one d).2, one_add_one_eq_two]
    rw [← mul_assoc, div_mul_cancel₀ _ hn]
    ring

end
end BCMacdonald.Pole

namespace BCMacdonald

/-- Equality of the paired row lengths at every zero-based row pair. -/
def Paired (lam : ℕ → ℕ) : Prop := ∀ i, lam (2 * i) = lam (2 * i + 1)

/-- Sum of the even-indexed rows among the first `2*r` rows. -/
def topCount (lam : ℕ → ℕ) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, lam (2 * i)

/-- Sum of the odd-indexed rows among the first `2*r` rows. -/
def bottomCount (lam : ℕ → ℕ) (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, lam (2 * i + 1)

theorem count_le (lam : ℕ → ℕ) (r : ℕ) (mono : Antitone lam) :
    bottomCount lam r ≤ topCount lam r := by
  unfold bottomCount topCount
  apply Finset.sum_le_sum
  intro i hi
  exact mono (by omega)

theorem count_eq_iff_paired {lam : ℕ → ℕ} {r : ℕ} (mono : Antitone lam)
    (tail : ∀ i, 2 * r ≤ i → lam i = 0) :
    topCount lam r = bottomCount lam r ↔ Paired lam := by
  constructor
  · intro h i
    by_cases hi : i < r
    · have hsum : (∑ j ∈ Finset.range r, lam (2 * j)) =
          ∑ j ∈ Finset.range r, lam (2 * j + 1) := h
      have heq := (Finset.sum_eq_sum_iff_of_le (fun j hj =>
        mono (by omega))).1 hsum.symm
      exact (heq i (Finset.mem_range.mpr hi)).symm
    · have hle : 2 * r ≤ 2 * i := by omega
      have hle' : 2 * r ≤ 2 * i + 1 := by omega
      rw [tail (2 * i) hle, tail (2 * i + 1) hle']
  · intro hp
    unfold topCount bottomCount
    apply Finset.sum_congr rfl
    intro i hi
    exact hp i

end BCMacdonald
