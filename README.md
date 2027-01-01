# Macdonald index duality for $B_n$ and $C_n$ in Lean 4

This repository proves **Theorem 1** of [the accompanying paper](Theory/Index-duality/index-duality.pdf). For every positive integer $n$, the two constant terms agree as formal power series over the integers in three independent variables $q,t,v$.

The [entry point](Theorem1.lean#L23-L35) proves `BCMacdonald.theorem_one`.

```lean
theorem theorem_one (n : ℕ) (hn : 1 ≤ n) : F_B n = F_C n
```

## 1. Download and build

Install [Git](https://git-scm.com/downloads) and [Elan](https://github.com/leanprover/elan), the Lean toolchain manager. Open a terminal in a directory where you want a fresh copy. The clone option preserves the original line endings, including on Windows.

```sh
git clone --config core.autocrlf=false https://github.com/niornob/BC-macdonald-index-duality.git
cd BC-macdonald-index-duality
lean --version
lake exe cache get
lake build
```

Run the commands from `lean --version` onward in the repository root. Expect **Lean 4.27.0**. Elan reads [lean-toolchain](lean-toolchain), and Lake uses [lake-manifest.json](lake-manifest.json) to select the pinned dependency revisions. Keep the manifest unchanged. The first run needs internet access.

The cache command fetches precompiled dependencies to save time. The checkout contains no compiled proof files. `lake build` compiles the local modules and checks the final theorem. Look for **Build completed successfully** and a zero exit status.

## 2. Check the statement against the paper

Compare §1, equation (1) of [index-duality.pdf](Theory/Index-duality/index-duality.pdf) with the definitions below. The header of `Theorem1.lean` uses the earlier filename `bc-macdonald.pdf`.

For each root $\alpha$ and level $j\ge 0$, write $x_{\alpha,j}=q^j z^\alpha$. Expanding the two denominators as geometric series gives the product whose constant term defines $F_R$.

$$
F_R(q,t,v)=\operatorname{CT}_z
\prod_{\alpha\in R}\prod_{j\ge 0}
\frac{(1-x_{\alpha,j})(1-tv x_{\alpha,j})}
     {(1-t x_{\alpha,j})(1-v x_{\alpha,j})}.
$$

| What to verify | Where to look |
| --- | --- |
| Both systems have all four sign choices $\pm e_i\pm e_j$ for $i<j$. The single-coordinate roots are $\pm e_i$ for $B_n$ and $\pm 2e_i$ for $C_n$. | [`Label` and `root`](Proof/Coefficients.lean#L9-L23) encode these choices. [`F_B` and `F_C`](Theorem1.lean#L23-L27) select scales 1 and 2. |
| Each site contributes the two numerator factors and two geometric sums. The constant term requires zero exponent in **every** torus variable. | [`factor`](Proof/Product.lean#L21-L29) constructs the factors. [`read` and `product`](Proof/Product.lean#L59-L71) extract the entry at $(k,a,b,0)$, where the last coordinate is the zero weight vector. |
| The infinite product defines an integer coefficient at every degree. | [`stable`, `F`, and `coeff_F`](Proof/Product.lean#L166-L198) prove stabilization, define the series, and identify its coefficients with [`SD3.coeff`](Proof/Coefficients.lean#L31-L56). The name `u` in the coefficient code means $t$. |
| The result holds for arbitrary $k,a,b$ and every $n\ge 1$. | [`raw_coeff_eq`](Proof/Comparison.lean#L304-L316) proves equality of the integer coefficients. [`theorem_one`](Theorem1.lean#L30-L34) uses equality of all coefficients to conclude equality in `MvPowerSeries (Fin 3) ℤ`. |

To read the coefficient of $q^k t^a v^b$, levels above $k$ can contribute only their constant term. Powers above $a$ in the first geometric sum or above $b$ in the second would exceed the requested flavor degree. The lemma `stable` proves that every larger cutoff gives the same answer.

## 3. Run an independent Lean check

After the build, save the following as **`Check.lean`** in the repository root. The first `example` spells out both root scales and the series type. The second asks for equality of the raw integer coefficients at every triple of degrees.

```lean
import Theorem1

#check BCMacdonald.theorem_one
#print axioms BCMacdonald.theorem_one
#print axioms MacdonaldIndex.stable
#print axioms MacdonaldIndex.coeff_F

example : ∀ n : ℕ, 1 ≤ n → (MacdonaldIndex.F n 1 : MvPowerSeries (Fin 3) ℤ) =
    MacdonaldIndex.F n 2 := BCMacdonald.theorem_one

example : ∀ n : ℕ, 1 ≤ n → ∀ k a b : ℕ,
    SD3.coeff n 1 k a b = SD3.coeff n 2 k a b := BCMacdonald.all_coefficients
```

Run the check in the same terminal.

```sh
lake env lean Check.lean
```

The check should exit successfully. The examples produce no output on success. The first two commands in the file should print the following, up to formatting.

```text
BCMacdonald.theorem_one (n : ℕ) (hn : 1 ≤ n) : BCMacdonald.F_B n = BCMacdonald.F_C n
'BCMacdonald.theorem_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The other two axiom reports should list the same three standard Lean axioms. They express propositional extensionality, classical choice, and soundness of quotient types. A report containing `sorryAx` or any additional axiom fails this check. The [guard at the end of the entry point](Theorem1.lean#L38-L40) also makes the build fail if the main theorem’s axiom report changes.

## Compare with the verified revision

The [original proof commit](https://github.com/niornob/BC-macdonald-index-duality/commit/c6f64aab03430e821ec10929d6bb07b907a7c46e) pins the sources, build configuration, and paper that were checked together. The following command compares those files with the downloaded revision and ignores README edits.

```sh
git diff --exit-code c6f64aab03430e821ec10929d6bb07b907a7c46e HEAD -- Theorem1.lean Proof lean-toolchain lakefile.toml lake-manifest.json Theory
```

No output and exit status zero mean those tracked files match. To build the original revision itself, run `git switch --detach c6f64aab03430e821ec10929d6bb07b907a7c46e` in a fresh clone before the build steps.
