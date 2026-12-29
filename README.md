# From two Vandermonde limits to a quadratic frequency cutoff

**Amos Poznanski** · Lean 4.36.0 · Apache-2.0

This project contains the [manuscript](FixedPower.pdf) *Sharp short-time prediction costs for energy and enstrophy at fixed Fourier magnitudes*, its [Typst source](paper/FixedPower.typ), Lean proofs and small reproducible computations. The registry target is the **conditional quadratic cutoff**, Lemma 3 through Corollary 4b in Sections 6 and 6.1. The formal result starts with explicit entrywise limits, column degree bounds and a constant-term identity for finitely many polynomial matrices. It ends with an integer frequency choice and a positive amplitude interval shared by every matrix. The paper's main PDE theorem has a written proof. Its full statement is outside the Comparator targets.

## Why integer sampling matters

An invertible matrix built at arbitrary real parameters need not describe a legal Fourier configuration. Frequencies must be integers. Coincident labels and unintended additive triples can change the leading interactions. A coarse bound that counts the total number of forbidden relations charges each scale for relations involving only other scales.

We instead keep track of the constraints that involve the coordinate being changed. For the proposed family, a column contributes one or three frequency labels. No coordinate is present in more than three of the $4s$ labels. The number of tests that can constrain any one coordinate is therefore quadratic in $s$. This is what allows integer sampling with a quadratic bound. The same argument applies to other polynomial matrix families with sparse linear restrictions. The general nonvanishing principle is closely related to Alon's [Combinatorial Nullstellensatz](https://web.math.princeton.edu/~nalon/PDFS/null2.pdf).

## Compared theorems

[Challenge.lean](Challenge.lean) gives the complete statements and model definitions. Its only holes represent the four requested proofs. [Ray.lean](Ray.lean) is the comparison root. It imports the grid and amplitude proofs from [Solution.lean](Solution.lean) and the limiting matrix proof from [Blocks.lean](Blocks.lean). The solution files never import the Challenge.

### PhaseGrid.sparseGrid

Let column $i$ be a vector of real polynomials evaluated at the single parameter $x_i$, with all entries of degree at most $d$. Suppose a nonsingular sample exists. Give each coordinate a finite grid containing more than $d$ plus the number of incident affine constraints. There is a nonsingular grid sample avoiding every nonconstant affine constraint. The lists may overcount incident constraints. There is no assumption of a simultaneous feasible starting point. The proof replaces each coordinate once, excluding roots and at most one value per incident constraint. The invariant records which coefficients of a surviving zero constraint must already be zero.

### PhaseGrid.triadGrid

For $s$ positive, take $4s$ linear labels, represented by coefficient vectors, with at most three nonzero at any coordinate. Assume the matrix has a nonsingular sample and its column degrees are bounded by $6s(2s+1)+2s+2$. Then there is a simultaneous integer sample in the interval

$$ K < m_i \le K+156s^2+20s+3 $$

that preserves nonsingularity. Any equality between two evaluated labels and any additive relation between three evaluated labels already holds as an identity of coefficient vectors. Repetitions and structural identities are allowed. The theorem includes the resulting bound on $3m_i+(s+1)n$. The positive-viscosity Fourier argument that verifies the degree and nonvanishing hypotheses is in Sections 4–5 of the manuscript.

### PhaseGrid.commonCutoff

Suppose a finite family of amplitude-polynomial matrices agrees with the sampled columns at zero after multiplying each column by a prescribed clearing factor. This is required only on nonresonant inputs inside the cutoff. The normalized determinants have nonzero constant terms. One interval of strictly positive amplitudes works simultaneously, even after restoring the prescribed power of the amplitude in each column. Finiteness is important. The polynomials $1-a\epsilon$ have a common nonzero constant term for positive integer $a$, yet their positive roots approach zero.

### PhaseGrid.cutoffFromRay

The strongest statement replaces the nonsingular-sample assumption with explicit entrywise convergence after row and column scaling. The limit has two diagonal blocks. Each is a transposed Vandermonde matrix at distinct positive nodes multiplied by explicit row and column factors. The second row factor uses the recurrence in Section 5.1. Lean proves nonvanishing of both determinants, passes from entrywise convergence to a nonsingular sample, and combines this with the preceding construction. The result gives one bounded tuple of integer scales and a common open amplitude interval for a finite collection of matrices. It applies for every positive viscosity satisfying its hypotheses.

The paper supplies the missing application to Fourier trees. Its pair and triple columns have exponents two and three respectively. The convergence assumptions, the local identity after clearing denominators and the reduction to a finite family of jet matrices are substantive hypotheses. The [audit report](FixedPower_Audit.pdf) and [text version](AUDIT.md) explain the proof and its limits.

## Additional Lean proofs

* [Jet.lean](Jet.lean) gives the sharp finite message count for a unit cube with coordinate tolerances $1/(2m_i)$, and computes the paired power grid count $b^{s(s+1)}$.
* [PathBounds.lean](PathBounds.lean) proves Lemma 2a for uniform path codes given an approximate linear expansion and, for the lower bound, a finite left inverse and realization of the entire coefficient cube. These hypotheses are explicit. The domain can combine time and observable index.
* Bands, Phase, SideInfo, Bezout and Repair port the earlier support inequalities, balance algebra, cost arithmetic, modular identities and finite determinant calculations. They include checks involving previously generated coefficients. They do not derive those coefficients from the PDE.

The entrywise estimates, conversion from Fourier trees to polynomials, smooth PDE estimates, inverse-function and Borsuk–Ulam steps, asymptotic coding reduction and shared noisy sensor extension remain mathematical arguments in the paper. Neither the finite witness nor the numerical tests are assumptions in the compared proofs. The bounds concern engineered initial families. A stationary turbulent distribution and practical forecasting speed are separate questions.

## Reproduction

Use the repository root with the pinned toolchain and a Linux environment supporting bubblewrap and user namespaces. The committed manifest specifies exact upstream revisions.

```bash
lake exe cache get Mathlib.LinearAlgebra.Vandermonde Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.Algebra.Monoid Mathlib.Algebra.Polynomial.Roots Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Basic.Real.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Prod Mathlib.Order.Interval.Finset.Nat Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build
lake comparator --config comparator.json
```

The four Challenge warnings are expected. See [VERIFICATION.md](VERIFICATION.md) for what was actually checked locally. To typeset with Typst 0.13.1 and rerun the included exact tests with Python 3.12 and SymPy 1.14.0, use

```bash
typst compile paper/FixedPower.typ FixedPower.pdf
typst compile paper/Review.typ FixedPower_Audit.pdf
python -m pip install -r checks/requirements.txt
python checks/replay.py
python checks/adversarial.py
python checks/limits.py
python checks/preflight.py
```

The replay uses a temporary directory. The limit check compares the actual signed Fourier columns to the two limiting blocks. The negative control checks that an additional triad can survive pairwise frequency separation. It also checks the strict grid size inequality and enumerates the incidence count through order parameter ten. The project requires no training weights. GitHub and registry publication are separate steps. The comparator path is `comparator.json`.

## Attribution

Amos Poznanski directed the research and is the responsible author and maintainer. OpenAI Codex (GPT-6) developed and checked proofs, wrote the formalization and prepared the exposition. QFON contributed exploratory symbolic fits and informed the choice of phase diagnostics. No independent proof discovery by QFON is claimed. See [formalization.yaml](formalization.yaml) and [AUDIT.md](AUDIT.md).
