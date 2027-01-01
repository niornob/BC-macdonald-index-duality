import Proof.Coefficients

namespace SD3

namespace Choice

def swap {a b : ℕ} (x : Choice a b) : Choice b a :=
  (x.1, x.2.1, x.2.2.2, x.2.2.1)

@[simp] theorem height_swap {a b : ℕ} (x : Choice a b) :
    height (swap x) = height x := by
  exact Nat.add_right_comm _ _ _

end Choice

def swapAssignment {n k a b : ℕ} (x : Assignment n k a b) : Assignment n k b a :=
  fun t => Choice.swap (x t)

def assignmentSwapEquiv (n k a b : ℕ) :
    Assignment n k a b ≃ Assignment n k b a where
  toFun := swapAssignment
  invFun := swapAssignment
  left_inv := by intro x; funext t; rfl
  right_inv := by intro x; funext t; rfl

@[simp] theorem qDegree_swapAssignment {n k a b : ℕ} (x : Assignment n k a b) :
    qDegree (swapAssignment x) = qDegree x := by
  simp [qDegree, swapAssignment]

@[simp] theorem uDegree_swapAssignment {n k a b : ℕ} (x : Assignment n k a b) :
    uDegree (swapAssignment x) = vDegree x := by
  rfl

@[simp] theorem vDegree_swapAssignment {n k a b : ℕ} (x : Assignment n k a b) :
    vDegree (swapAssignment x) = uDegree x := by
  rfl

@[simp] theorem sign_swapAssignment {n k a b : ℕ} (x : Assignment n k a b) :
    sign (swapAssignment x) = sign x := rfl

@[simp] theorem weight_swapAssignment {n k a b : ℕ} (scale : ℤ)
    (x : Assignment n k a b) :
    weight scale (swapAssignment x) = weight scale x := by
  funext i
  simp [weight, swapAssignment]

theorem term_swapAssignment {n k a b : ℕ} (scale : ℤ)
    (x : Assignment n k a b) :
    term scale (swapAssignment x) = term scale x := by
  simp only [term, qDegree_swapAssignment, uDegree_swapAssignment,
    vDegree_swapAssignment, weight_swapAssignment, sign_swapAssignment]
  simp only [and_left_comm]

theorem coeff_swap (n : ℕ) (scale : ℤ) (k a b : ℕ) :
    coeff n scale k a b = coeff n scale k b a := by
  unfold coeff
  exact Fintype.sum_equiv (assignmentSwapEquiv n k a b)
    (fun x => term scale x) (fun x => term scale x)
    (fun x => (term_swapAssignment scale x).symm)

end SD3

namespace BCMacdonald

/-- At index (k,a,b) the coefficient of q^k t^a v^b is a finite signed
sum over the roots and q-levels 0 through k. The scale of each single
coordinate root is 1 for B and 2 for C. -/
abbrev raw (n : ℕ) (scale : ℤ) := SD3.coeff n scale

/-- The coefficient form of Theorem 1. -/
def AllRanks : Prop := ∀ n : ℕ, 1 ≤ n → SD3.Duality n

end BCMacdonald
