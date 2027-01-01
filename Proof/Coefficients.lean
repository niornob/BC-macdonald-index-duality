import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace SD3

abbrev Weight (n : ℕ) := Fin n → ℤ

abbrev PairIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Label (n : ℕ) := (Fin n × Bool) ⊕ (PairIndex n × Bool × Bool)

def signedUnit {n : ℕ} (i : Fin n) (s : Bool) : Weight n :=
  fun t => if t = i then (if s then 1 else -1) else 0

/-- Take scale 1 for B and 2 for C. The two signs on a pair are independent. -/
def root {n : ℕ} (scale : ℤ) : Label n → Weight n
  | .inl (i, s) => fun t => scale * signedUnit i s t
  | .inr (ij, s, t) => signedUnit ij.val.1 s + signedUnit ij.val.2 t

abbrev Site (n k : ℕ) := Label n × Fin (k + 1)
abbrev Choice (a b : ℕ) := Bool × Bool × Fin (a + 1) × Fin (b + 1)
abbrev Assignment (n k a b : ℕ) := Site n k → Choice a b

instance assignmentFintype (n k a b : ℕ) : Fintype (Assignment n k a b) :=
  @Pi.instFintype (Site n k) (fun _ => Choice a b) _ _ (fun _ => inferInstance)

namespace Choice
variable {a b : ℕ}

def negCount (x : Choice a b) : ℕ := x.1.toNat + x.2.1.toNat
def uDeg (x : Choice a b) : ℕ := x.2.2.1.val + x.2.1.toNat
def vDeg (x : Choice a b) : ℕ := x.2.2.2.val + x.2.1.toNat
def height (x : Choice a b) : ℕ := negCount x + x.2.2.1.val + x.2.2.2.val
end Choice

variable {n k a b : ℕ}

def qDegree (x : Assignment n k a b) : ℕ := ∑ t, t.2.val * Choice.height (x t)
def uDegree (x : Assignment n k a b) : ℕ := ∑ t, Choice.uDeg (x t)
def vDegree (x : Assignment n k a b) : ℕ := ∑ t, Choice.vDeg (x t)
def sign (x : Assignment n k a b) : ℤ := (-1 : ℤ) ^ (∑ t, Choice.negCount (x t))

def weight (scale : ℤ) (x : Assignment n k a b) : Weight n :=
  fun i => ∑ t, (Choice.height (x t) : ℤ) * root scale t.1 i

def term (scale : ℤ) (x : Assignment n k a b) : ℤ :=
  if qDegree x = k ∧ uDegree x = a ∧ vDegree x = b ∧ weight scale x = 0
  then sign x else 0

/-- Raw coefficient of q^k u^a v^b, before Weyl and Cartan normalization. -/
def coeff (n : ℕ) (scale : ℤ) (k a b : ℕ) : ℤ :=
  ∑ x : Assignment n k a b, term scale x

def Duality (n : ℕ) : Prop := ∀ k a b : ℕ, coeff n 1 k a b = coeff n 2 k a b

end SD3
