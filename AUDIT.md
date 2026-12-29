# Adversarial review of the quadratic cutoff

29 December 2026 · OpenAI Codex (GPT-6) · Internal mathematical review

**Verdict.** I found no fatal gap in the sufficient quadratic cutoff as stated in Theorem 1 of [FixedPower.pdf](FixedPower.pdf). This is a fresh derivation from the Fourier equation with independent computational checks. The review was performed within the same AI-assisted research program. External specialist review is outstanding. The Lean results establish an algebraic implication with explicit hypotheses. Their exact boundary is recorded in [VERIFICATION.md](VERIFICATION.md).

## Claim under review

Fix integers $1\le n\le K$, $r\ge3$ and viscosity $\nu>0$. Put $s=r-2$. The support can be selected so that the PDE and every square Galerkin model with

$$N\ge N_*=3(K+156s^2+20s+3)+(s+1)n$$

have a common phase center, common powers and a nonsingular $2s$ by $2s$ phase Jacobian of the first $s$ derivatives of injection and palinstrophy. Frequencies and the amplitude interval may depend on the fixed parameters. For $r=6$, $K=7$, $n=4$, the formula gives 7,778. This upper bound says nothing about necessity. In particular a separate certificate at $N=8$ concerns one specified truncation.

## Attacks and findings

### 1. Could a different group alter a leading column?

Diffusion preserves the wavevector. Forcing adds only a vertical frequency. Vorticity multiplication adds wavevectors, and both scalar outputs have zero total horizontal frequency. Phase sensitivity requires at least one initial leaf with a marked angle.

At degree two a matched mode and its conjugate carry zero net phase. Two distinct modes with equal horizontal magnitude can only be the designated pair. At degree three the absolute horizontal labels obey a signed sum of the form $a+b=c$. A marked triple leg has label $3m$. Among identities in the independent variables only $m+2m=3m$ contains this leg. The repeated-leaf identity $m+m=2m$ contains no marked triple leg. Thus taking the designated leading coefficient before mixing gives the right answer on admissible tuples. These arguments retain every force insertion.

**Negative control.** With $n=4,K=7$, use pairs 8 and 15 and triples 11 and 18. The eight labels are distinct, yet $(15,11)+(18,0)=(33,11)$. This is an extra closing triad involving the marked leg of the first triple. For unit magnitudes its cubic palinstrophy derivative has a cosine coefficient of $-42528/865$ while the corresponding energy and enstrophy contractions vanish. Its angular derivative can vanish at a special phase center. The example refutes isolation from distinctness alone as an identity in the phases. It makes no claim of rank loss at the chosen center. See [adversarial.py](checks/adversarial.py).

### 2. Can mean removal or denominators invalidate polynomial sampling?

The high leaves of each surviving column are a closing pair or triple up to reversal. A subtree has a subset of those leaves and at most $s$ vertical force shifts. For a triple the sum of any two signed closing legs equals the negative of the third. For a pair its entire sum is vertical and independent of the scale. Proper nonempty subsets always have nonzero horizontal frequency. Testing for the mean therefore cannot cause a scale-dependent switch on $m>K$.

Every variable denominator is the squared length of a singleton shifted by $(0,\ell n)$, $|\ell|\le s$, possibly after sign reversal. At most three singletons and $2s+1$ shifts give degree at most $6(2s+1)$ for their product $H$. It is positive on the entire admissible scale range. An ordered expansion before symmetrizing has at most $s$ denominators, including repetitions. The common multiplier $H^s$ suffices. Each heat or cross-product numerator costs at most two degrees, and the moment weight at most two more. This yields the column bound $6s(2s+1)+2s+2$. Constant nonzero vertical denominators are real coefficients.

### 3. Does the scaled determinant actually survive?

Take $m_i=L b_i$ with fixed distinct positive integer nodes. This tests the isolated columns as rational functions. The ray is allowed to be resonant. The proof never infers that its combined flow is admissible.

Of $j$ operations write $k$ for the quadratic and $f$ for the forcing operations. The initial degrees are $1+k-f$ for injection and $2+k-f$ for palinstrophy. Purely linear and constant terms have zero angular derivative here. A heat factor is at most order $L^2$. A generic vorticity interaction costs at most order $L$.

At the outer interaction feeding the forced mode, both inputs are vertical or both have horizontal size at least $L$. The vertical case has zero signed area. In the other case the area is order at most $L$ and the difference of inverse squared lengths is order at most $L^{-3}$, since the inputs sum to the fixed forced mode. Summing the two orders therefore gives $O(L^{-2})$. The polarized bilinear map justifies the cancellation under differentiation. For palinstrophy without force insertions an innermost interaction has two high inputs and costs only $O(1)$. The moment weight costs at most $O(L^2)$.

The resulting exponents are $2j-k-2f-3$ for injection and $2+2j-k-2f-\mathbf1_{f=0}$ for palinstrophy. Only $k=1,f=0$ can survive the respective row scalings. This term has the correct amplitude degree for just one of the two groups in either case. In particular the off-diagonal blocks tend to zero.

For a pair the symmetrized coefficient at the forced mode is $nF(m)$ with $m^2F(m)\to n/2$. The derivative of the real pair product has sign minus at the center, canceled by the minus sign in injection. For a triple a direct calculation in receiving order gives $-1/10,9/10,-4/5$. Their sum and the inverse-length weighted sum vanish. Their length-weighted sum is $-18/5$. This yields $C_1=36/5$ after conjugacy and angular differentiation. At higher orders the bracket in Section 5.1 is strictly negative. The scaled row factors never vanish at positive viscosity. Both limiting blocks are weighted transposed Vandermonde matrices in the squared nodes. No uniform conditioning as viscosity tends to zero follows.

### 4. Can avoiding resonances destroy rank?

Replace the scale coordinates one at a time, starting from any nonsingular real sample of the cleared matrix. The determinant as a polynomial of the current coordinate has the degree of at most one column. The current point witnesses that this univariate polynomial is nonzero. A linear test with a nonzero coefficient at that coordinate rules out at most one more value. A test vanishing after the replacement must have been zero before it with zero coefficient at that coordinate. The invariant is essential because the starting sample need not satisfy the restrictions.

For $q=4s$ labels and at most three active at one coordinate, the ordered tests that can involve it number at most

$$q^2+q^3-(q-3)^2-(q-3)^3 = 144s^2-84s+18.$$

Counting repeated labels overestimates the true number. Using $144s^2+12s$ and adding the degree bound gives $156s^2+20s+2$. One extra grid point is essential to this argument. For the matrix $[x]$, constraint $x-1$ and grid $\{0,1\}$, equality with degree plus incident count leaves no good point. The control script also enumerates the counts through $s=10$.

### 5. Is one amplitude valid for infinitely many truncations?

Leading subtrees are bounded by $3\max m_i+(s+1)n$ in square norm. This does not control every higher-order amplitude coefficient. A separate bound uses at most $s+1$ initial or force leaves per differentiated vorticity factor, including each factor of a moment derivative. Thus all jet calculations stabilize for cutoffs at least $(s+1)$ times the largest initial or forced frequency. On the bounded scale grid one common stabilization threshold works. The finite family includes the stabilized PDE jet.

The first potentially nonzero determinant coefficient occurs at amplitude degree $5s$. Its nonzero value is the isolated leading determinant. Dividing the columns by their prescribed amplitude powers gives polynomial matrices with nonzero constant determinants. Finite root avoidance yields one positive interval for all models. Pointwise nonvanishing alone would fail for the infinite family $1-a\epsilon$, $a=1,2,\ldots$. The finiteness argument closes precisely this gap.

### 6. Does the rank statement imply the claimed forecasting cost?

The two balance equations have derivative block determinant $-2\nu$. The inverse function theorem applies locally in the active angles for fixed powers. Time derivatives and uniform remainders follow from the weighted Fourier contraction argument in Section 7. Sampling a Taylor polynomial at fixed normalized times controls coefficient differences at scales $h^{r-j}$. A continuous low-dimensional encoder identifies antipodal points on a fixed sphere. A finite message covers at most a box of the stated scales. The resulting exponent is twice the sum from 1 to $s$. For an arbitrarily prescribed error constant the upper bound also quantizes order $r$ at fixed precision. An endpoint-only, discontinuous-real or average-case problem could have a different answer.

## Reproduction and limits

* Four independently implemented Gaussian-rational examples compare the isolated columns to mixed projected columns, retaining the forcing. All agree exactly and all four determinants are nonzero. The script uses Taylor coefficients and signed substitutions for the marked linear contribution. It does not derive its output from the archived determinant.
* Five finite-field examples through order seven check a distinct implementation. A nonzero modular value certifies nonzero for the exact expression when the reduction is defined. The examples cannot prove a statement over every order and viscosity.
* The one-shell calculation reconstructs the degree-11 polynomial for the eight-column center. Seven changes of variable give 84 strictly positive rational coefficients. Other charts and smaller fixed minors can have positive roots. Row independence of the full matrix supplies the smaller-order ranks.
* The full Navier–Stokes theorem requires the analytic and combinatorial arguments above. No trained weights enter the proofs. This review establishes neither priority nor practical speedup. The grid method is closely related to standard polynomial nonvanishing. The main research claim is the fixed-magnitude realization and its consequences.

Run the commands in [README.md](README.md) to reproduce the computations.

## Correction found during this review

The initial version of the new Gaussian-rational diagnostic subtracted the two signed evaluations in the wrong order. It returned the negative of every angular column. Equality of mixed and isolated columns could not detect this because both used the same routine. Even the determinant has unchanged sign because it has $2s$ columns. A separate comparison with the large-scale formulas detected the inversion.

At $\theta=\pi/2$, the derivative of both the marked coefficient and its conjugate, divided by the common amplitude, is $-1$. The corrected code takes the value at minus one minus the value at plus one, divided by two. It checks every pair against $F(m)$ in the first injection row and every triple against $36m^2/5$ in the first palinstrophy row. The four exact determinants were unchanged. The one-shell script and modular implementation use angular tangents directly.

[limits.py](checks/limits.py) now checks the predicted signed diagonal limits and the disappearing cross terms on two isolated rays, using exact rational arithmetic through derivative orders four and five. At each of three scale values, the error is normalized by the corresponding nonzero limiting diagonal value in the same row. Each of the four maximum errors is nonincreasing over each sampled sequence and below $10^{-3}$ at the largest scale. This is a finite diagnostic. The asymptotic proof still rests on the interaction estimates in Section 5.
