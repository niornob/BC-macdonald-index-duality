import Proof.Product
import Proof.Comparison

/-! # Theorem 1 of Theory/bc-macdonald.pdf

For R = Bₙ or Cₙ the series in equation (1) is

  CT_z ∏_{α ∈ R} ∏_{j ≥ 0} (1 − x)(1 − tvx) / ((1 − tx)(1 − vx)),
  where x = q^j z^α.

The coordinates 0, 1, 2 of the formal power series are q, t, v.
`Proof/Coefficients.lean` defines the signed roots.
`Proof/Product.lean` proves that every coefficient of the product
stabilizes and identifies it with a finite signed sum.
`Proof/Comparison.lean` proves equality of those sums in every positive rank.

Build with `lake build` from the directory containing this file.
-/

namespace BCMacdonald
open MacdonaldIndex

/-- Bₙ has ±eᵢ as well as all ±eᵢ ± eⱼ for i < j. -/
noncomputable def F_B (n : ℕ) : MvPowerSeries (Fin 3) ℤ := F n 1

/-- Cₙ has ±2eᵢ as well as all ±eᵢ ± eⱼ for i < j. -/
noncomputable def F_C (n : ℕ) : MvPowerSeries (Fin 3) ℤ := F n 2

/-- Theorem 1. The two constant terms agree in ℤ⟦q,t,v⟧. -/
theorem theorem_one (n : ℕ) (hn : 1 ≤ n) : F_B n = F_C n := by
  apply MvPowerSeries.ext
  intro d
  rw [F_B, F_C, coeff_F, coeff_F]
  exact raw_coeff_eq n hn (d 0) (d 1) (d 2)

end BCMacdonald

/-- info: 'BCMacdonald.theorem_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BCMacdonald.theorem_one
