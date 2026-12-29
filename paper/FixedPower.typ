#set document(title: "Sharp short-time prediction costs for energy and enstrophy at fixed Fourier magnitudes", author: "Amos Poznanski")
#let ink = rgb("#172c40")
#let acc = rgb("#006962")
#let muted = rgb("#486075")
#set page(paper: "a4", margin: (x: 25mm, y: 25mm),
  header: context { if counter(page).get().first() > 1 {
   set text(size: 8pt, fill: muted, font:"Libertinus Serif")
   [A. POZNANSKI #h(1fr) FIXED FOURIER MAGNITUDES]
   v(-2pt)
   line(length:100%,stroke:0.4pt+rgb("#a4b9bf")) } },
  footer: context {set text(size:8.5pt,fill:muted)
    [Research manuscript #h(1fr) #counter(page).display("1")]})
#set text(font: "Libertinus Serif",size:11.85pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.68em,spacing:0.86em)
#show heading.where(level:1):it=>block(above:5pt,below:10pt)[#text(size:17pt,fill:ink,weight:"bold",it.body)]
#show heading.where(level:2):it=>block(above:10pt,below:5pt)[#text(size:12.4pt,fill:acc,weight:"bold",it.body)]
#let thm(label,txt)=block(fill:rgb("#edf5f3"),inset:10pt,width:100%,breakable:false)[#text(weight:"bold",fill:acc)[#label.] #txt]
#let refline(no,body)=block(above:5pt,below:3pt)[#text(fill:acc,weight:"bold")[#no.] #body]
#let caption(body)=block(above:4pt)[#text(size:9.5pt,fill:muted,body)]
#text(size:9pt,weight:"bold",fill:acc)[ANALYSIS OF PDEs #h(1fr) PREPRINT   /   29 DECEMBER 2026]
#v(6pt)
#text(size:23pt,weight:"bold")[Sharp short-time prediction costs for energy and enstrophy at fixed Fourier magnitudes]
#v(6pt)
#text(size:14pt)[Amos Poznanski]
#v(8pt)
#line(length:100%,stroke:0.8pt+acc)
== Abstract
We ask how much additional information is needed to predict the paths of kinetic energy and enstrophy when all low Fourier coefficients and all initial Fourier magnitudes are known. For the two-dimensional incompressible Navier–Stokes equation with monochromatic forcing on the periodic square, we construct finite Fourier supports on which the answer is sharp at every fixed integer order $r >= 3$. For uniform error $O(h^r)$ throughout $[0,h]$, one needs exactly $2(r-2)$ simultaneous continuous real measurements. With arbitrary finite messages and any fixed positive error constant the minimum bit cost is
$ (r-2)(r-1) log_2 (1/h) + O(1). $
The construction uses a phase Jacobian with two independent Vandermonde limits. Selecting its frequency scales separately gives a sufficient square cutoff of order $r^2$ for every positive viscosity at fixed forcing and resolved cutoff. Outside a finite exceptional set per order and model, a linear cutoff suffices. We also give a small exact Galerkin certificate and a consequence for imperfect initial moment readings.

== 1. The question
The power of each Fourier coefficient determines every quadratic spectral moment. It does not determine the relative phases entering the nonlinear transport. We ask how many independent effects of those phases reach two scalar paths before a specified Taylor order. For example, an order-six forecast on our family requires eight continuous scalar readings even if the decoder knows the entire initial power spectrum mode by mode. The same task requires $20 log_2 (1/h)+O(1)$ bits when only finite messages may be sent.

Our argument separates a flow-specific rank calculation from a geometric coding calculation. The lower bound is local on an explicitly constructed family. It does not concern average performance under an invariant measure. Neither measurement cost counts the work required to compute its input. The question would change if the encoder could send discontinuous real numbers or if the loss were imposed only at one time.
#v(1fr)
#caption[Keywords · Navier–Stokes equations, Fourier phases, short-time observability, metric entropy. Mathematics Subject Classification (2020) · 35Q30, 76D05, 94A29.]
#pagebreak()
= 2. Flow, information and main result
On $(RR "/" (2 pi ZZ))^2$ take forcing $(sin(n y),0)$, mean-zero velocity, periodic pressure and viscosity $nu > 0$. Let $w_k$ be the vorticity coefficients in the basis $exp(i k dot x)$ with conjugacy $w_(-k)=overline(w_k)$ and $w_0=0$. Write $lambda_k=|k|^2$ and $e=(0,n)$. For nonzero $k$,
#set math.equation(numbering: "(1)")
$ dot(w)_k = -nu lambda_k w_k - n/2 bold(1)_(k in {e,-e})
  + sum_(p+q=k) (p_y q_x - p_x q_y)/lambda_p w_p w_q . $ <ode>
Sums omit zero inputs. For square Galerkin projection retain only frequencies with $norm(k)_infinity <= N$ at every step. Define
$ (E,Z,P) = 1/2 sum_(k != 0) |w_k|^2 (1/lambda_k,1,lambda_k), quad I = -op("Re")(w_e)/n . $
Here $P$ denotes palinstrophy. Integration by parts, including orthogonality of the Galerkin projector, gives the standard balances [1]
$ E' = I - 2 nu Z, quad Z' = n^2 I - 2 nu P . $ <bal>
#set math.equation(numbering: none)
The decoder knows every initial coefficient through cutoff $K$ and every power $|w_k (0)|^2$. Both parties know the model. The encoder sees the exact initial state. On a given compact initial family, let $d$ be the least dimension of a continuous map into $RR^d$ admitting a decoder with uniform maximum error $O(h^r)$ on both entire paths. Maps may depend on $h$. For $C>0$, let $M_C (h)$ be the minimum number of unrestricted messages giving maximum error at most $C h^r$.

#thm("Theorem 1")[
Let $r >= 3$ and $1 <= n <= K$ be integers. Put $s=r-2$,
$ G=156s^2+20s+2, quad N_"∗" = 3(K+G+1)+(s+1)n . $
For every $nu > 0$ there is a finite-support phase torus with zero low modes and fixed powers for which, on the full PDE and every square model $N >= N_"∗"$,
$ d=2s, quad log_2 M_C (h) = s(s+1) log_2 (1/h) + O(1) . $
The bounds already hold on a compact neighborhood of a common phase center. The powers may depend on the parameters. Constants are for fixed parameters and model.
]
The lower bound asserts the existence of hard initial families. A single fixed finite projection cannot realize unbounded rank for increasing order. The cutoff is a sufficient bound on Fourier indices, distinct from a necessary resolution for numerical integration.
#pagebreak()
= 3. From derivative rank to information
The side data determine $E,Z,P,I$ at time zero, hence both first derivatives. All time derivatives below are evaluated at zero. Write $J$ for the list of derivatives of $I,P$ of orders $1,...,s$. We use the word jet for such a finite list.
#thm("Lemma 2")[
Suppose the phase derivative of $J$ has rank $2s$ at one point of a smooth fixed-power family with fixed low data. Suppose $E,Z$ have uniform time derivative bounds through order $r+1$ on a compact neighborhood. Then the costs of Theorem 1 hold on a sufficiently small compact neighborhood.
]
*Proof.* By the balance equations (3), the map to the derivatives of $E,Z$ of orders $2,...,r-1$ is block triangular with diagonal blocks
$ mat(1,0;n^2,-2nu). $
It is invertible. Freeze excess parameters and apply the inverse function theorem to obtain a closed ball of variable Taylor coefficients of positive fixed radius in $RR^(2s)$ with a continuous inverse into the family.

If two states share a message and reconstruction, their output differences are uniformly $O(h^r)$. Subtract the Taylor polynomials through degree $r-1$ and put $t=h tau$. Evaluation at $r$ distinct fixed nodes of $[0,1]$ is an invertible linear map on the polynomials of degree at most $r-1$. Its inverse has a fixed norm. Thus each coefficient of order $j$ differs by at most a constant times $h^(r-j)$. All constants are uniform on the patch.

A continuous encoder into dimension below $2s$ identifies an antipodal pair on the ball boundary by Borsuk–Ulam [2,3]. This contradicts the preceding estimate for sufficiently small $h$. Conversely sending the coefficients suffices. For finite messages a nonempty message class lies in a box of volume at most a constant times
$ product_(j=2)^(r-1) h^(2(r-j)) = h^(s(s+1)). $
Outer volume suffices for arbitrary encoders. Comparing with the ball gives the lower bound. Conversely use meshes $delta h^(r-j)$ on the bounded coefficient ranges. Include the two order-$r$ coefficients with mesh $delta$, which costs a bounded factor. The uniform remainder is $O(h^(r+1))$. Choosing $delta$ small and then $h$ small gives any specified $C>0$. #h(1fr) $square$
== Why the entire interval matters
The interpolation argument needs distinct sampling nodes. If one required only the two endpoint values, a continuous encoder could compute and send those two values directly. A communication lower bound for paths cannot be transferred to that task.
#pagebreak()
= 3.1. A finite coding statement
We make the finite-dimensional part of the proof explicit. This also specifies the interface between path approximation and information bounds in the accompanying formal proofs. Write $T$ for any observation set, possibly including both time and a channel index. For a finite set of coordinates consider
$ Y_x (t) = sum_i B_i (t) a_i x_i, quad 0 <= x_i <= 1. $
Suppose the true paths $F_x$ are within $R$ of $Y_x$ uniformly. Assume the basis has a left inverse at finite nodes, so that
$ sum_j L_(i j) B_k (t_j) = delta_(i k) . $
Fix positive integers $m_i$ and a path tolerance $eta$.
#thm("Lemma 2a · pathLower and pathUpper")[
If every coefficient vector in the cube is realized and $a_i != 0$, every code has at least $product_i m_i$ messages whenever
$ m_i (R+eta) sum_j |L_(i j)| <= |a_i| / 2 quad "for each" i . $
Conversely a code with $product_i m_i$ messages suffices on any subset if
$ R + sum_i |B_i (t) a_i| / (2 m_i) <= eta quad "for every" t . $
]
*Proof.* Apply the left inverse to each decoded path and divide coordinate $i$ by $a_i$. The recovered coordinate has error at most $1/(2m_i)$ by the first inequality. Take the product of the point sets
$ { k/(m_i - 1/2) : k = 0,...,m_i-1 }. $
The separation in any differing coordinate exceeds $1/m_i$, so two of these points cannot share a message. For the upper bound send the indices of equal-length intervals in each axis, decode their midpoints, and synthesize the linear combination. The second inequality bounds the path error. #h(1fr) $square$

For the lower bound in Lemma 2, take a fixed cube inside the jet ball and subtract its known offset. Use the monomials $tau^j$ on each channel, scaled by the side lengths times $h^j$. A finite left inverse exists by the interpolation argument. The tolerances and residuals have order $h^r$, so the resolutions may be constant multiples of $h^(j-r)$ rounded down. For the upper bound include order $r$ and use a bounded box, rounding the resolutions up. At reciprocal integer scale $b$ the idealized two-channel grid has
$ product_(k=1)^s (b^k)^2 = b^(s(s+1)) $
words. The formal lemmas prove the finite inequalities. Passage to the specific flow and its asymptotic constants is the analytic argument of the paper.
#pagebreak()
= 4. A sparse family of initial phases
Use $s$ pair groups and $s$ triple groups. Each group has an integer scale $m>K$, with its own variable. The listed modes in one group are
$ "pair" quad (m,m),(-m,n-m), $
$ "triple" quad (m,0),(2m,m),(3m,m). $
Include the conjugate negative modes. Every listed coefficient has modulus $epsilon>0$. Only the last one in each group has a variable angle, centered at $pi/2$. All other listed coefficients are positive real.

The horizontal magnitudes, without multiplicity within a pair, give $4s$ linear labels in the $2s$ independent scale variables. A pair supplies $m$ and a triple supplies $m,2m,3m$. We impose two conditions. Distinct labels have distinct numerical values. Every relation $a+b=c$ among labels, with repetition allowed, holds identically in the formal variables. Within a triple the identities are $1+1=2$ and $1+2=3$ times that scale, up to swapping summands. Section 6 constructs a tuple with these properties.

== Leading amplitude terms
Differentiate (1) at time zero by the product rule. Each term in a phase column is polynomial in $epsilon$. Its degree is the number of initial leaves. A constant-force leaf contributes zero horizontal frequency. Diffusion preserves frequency and multiplication adds it. Every term in the two scalar outputs must therefore have zero net horizontal frequency.

No degree-zero term has phase dependence, and one high leaf cannot close. At degree two the only angle-dependent possibilities are a designated pair or its conjugate. Opposite copies of the same mode cancel their phase. At degree three a term sensitive to a last triple angle must contain its multiplicity-three label. Our restrictions allow only the other two labels of that same triple. In particular $1+1=2$ does not involve the differentiated angle. This also handles repeated leaves.

Divide the pair columns by $epsilon^2$ and the triple columns by $epsilon^3$ and take $epsilon$ to zero. Each limiting column now depends only on its own scale. Compute it from that group in isolation, retaining the forcing. These column functions are defined even at scale assignments where combining the groups would violate the restrictions. Denote their matrix by $A$.
== A useful distinction
An angular variation of a prescribed magnitude preserves all the free data exactly. Replacing it by a variation from a zero amplitude without this limiting argument would give a direction in a different information problem.
#pagebreak()
= 5. Nonvanishing of the isolated matrix
For a fixed positive viscosity we prove that $det A$ is a nonzero rational function of the scales. Only for this proof set $m_i=L b_i$ with distinct positive integers $b_i$ and take $L$ to infinity. The isolated columns are defined independently. The ray need not itself satisfy the combined frequency restrictions.
== Counting orders
In a word of $j$ differentiations, let $k$ count quadratic operations and $f$ replacements by constant force. The number of initial leaves equals $1+k-f$ for $I$, and $2+k-f$ for $P$. Linear words without interactions give no phase derivative. Each heat factor is $O(L^2)$. Each generic quadratic coefficient is $O(L)$ since its absolute value is at most $|q|/|p|$, all frequencies have size $O(L)$, and each nonzero integer frequency has length at least one.

For $I$ the outermost nonlinear vertex feeds the forced mode, possibly through further heat factors. Its two inputs either are both vertical or have opposite nonzero horizontal components of size at least $L$. In the first case the area vanishes. In the second the area is $O(L)$, while the difference of the two squared lengths is $O(L)$. Adding the two input orders therefore costs only $O(L^(-2))$. This symmetrization is valid also in the differentiated equation by polarization. For $P$ take the weight $O(L^2)$ into account. If $f=0$, an innermost nonlinear vertex has two high inputs and costs $O(1)$. For $k >= 1$ the powers of $L$ are bounded by
$ I: 2j-k-2f-3, quad P: 2+2j-k-2f-bold(1)_(f=0). $
Only $k=1,f=0$ can reach $2j-4$ for injection or $2j$ for palinstrophy. These are finite estimates at fixed order. With exactly one interaction and no forcing, the required amplitude degree is two for $I$ and three for $P$. This eliminates both off-diagonal blocks in the scaled limit.
== Injection coefficient
Set $q(m)=4m^2-2m n+n^2$ and
$ F(m) = (m(2m n-n^2))/(2m^2(m^2+(n-m)^2)). $
The two interaction orders of the pair at $e$ give $n F(m)$. The angular derivative of its real product is $-1$ after removing the common amplitude. Summing the possible placements of the one nonlinear operation gives
$ F(m) nu^(j-1) sum_(t=0)^(j-1) (-q(m))^t (-n^2)^(j-1-t). $
Here $t$ heat derivatives act on the product of inputs. Their sum of eigenvalues is $-nu q(m)$. Only $t=j-1$ contributes in the scaled limit.
#pagebreak()
= 5.1. Palinstrophy and the two limits
The squared receiving lengths for the three legs of a triple are $m^2$ times $1,5,10$. For clarity put $u=(m,0)$, $v=(2m,m)$, $z=u+v$. The receiving modes $u,v,z$ have respective input pairs $(z,-v),(z,-u),(u,v)$. Each coefficient is the signed area times the difference of inverse squared lengths. Adding the two orders gives $-1/10,9/10,-4/5$.

For a fixed placement let $t$ heat derivatives act on the quadratic moment before it becomes cubic. They multiply a receiving weight $lambda$ by $(-2nu lambda)^t$. The remaining $j-1-t$ act on the three factors, adding their eigenvalues to $-16nu m^2$. Both signs of each leg contribute and the angular derivative of the real triple product is $-1$. The sum is $C_j nu^(j-1) m^(2j)$, where
$ C_j = -2(-1)^(j-1) sum_(t=0)^(j-1) 16^(j-1-t) 2^t (-1/10 + 9/2 5^t - 8 dot 10^t). $
Each bracket is strictly negative. Equivalently $C_j=(-1)^(j-1) A_j / 5$, with $A_0=0$ and $A_(d+1)=16A_d+2^d (1+80 dot 10^d -45 dot 5^d)$. This is the recurrence used in Lean.
== The limiting matrix
Scale order-$j$ rows of $I$ by $L^(4-2j)$ and those of $P$ by $L^(-2j)$. The two diagonal blocks have respective limits
$ n/2 (-4nu)^(j-1) b_i^(2j-4), quad C_j nu^(j-1) b_i^(2j). $
Factor the nonzero row constants and the column weights $b_i^(-2)$ and $b_i^2$. Each remaining block is a Vandermonde matrix on distinct squares. The scaled determinant tends to a nonzero number. Consequently $det A$ is not the zero rational function.
== Clearing denominators
For a surviving isolated-column term, the high leaves have the signs of its closing pair or triple up to reversal. Any subtree has a subset of those leaves plus a vertical displacement $(0,ell n)$, $|ell| <= s$. Empty or full subsets give constant vertical frequencies. Every proper nonempty subset of a triple is a singleton or its negative, and the same assertion holds for a pair. Such subsets have nonzero horizontal component. Thus rejection of the mean does not change with $m>K$.

Let $H(m)$ be the product of the squared lengths of the listed singletons shifted by all such displacements. Sign reversal uses the opposite shift. This positive polynomial has degree at most $6(2s+1)$. In the ordered expansion each interaction adds one denominator. Multiplying a column by $H(m)^s$ clears every nonconstant denominator. Each heat or interaction numerator has degree at most two and the moment weight contributes at most two more. The cleared column has degree at most $d_0=6s(2s+1)+2s+2$.
#pagebreak()
= 6. Choosing the integer frequencies
The next lemma is an elementary polynomial grid argument related to the combinatorial Nullstellensatz [4]. We give a coordinatewise proof because it records precisely the local count of constraints used in the formalization.
#thm("Lemma 3 · sparseGrid")[
Let column $i$ of a square real matrix be a polynomial vector in the single variable $x_i$, of degree at most $d_0$. Suppose some real sample gives a nonsingular matrix. Let a family of affine constraints be given, with at most $B_i$ constraints having a nonzero coefficient at $i$. If each grid $S_i$ has more than $d_0+B_i$ elements, a nonsingular sample exists on the product of the grids at which no nonconstant constraint vanishes.
]
*Proof.* Begin at a nonsingular sample. Visit each coordinate once. With the others fixed, the determinant has degree at most $d_0$ by column linearity. It is nonzero at the current point. Exclude its roots and the at most $B_i$ values forbidden by the constraints with nonzero coefficient there. Choose a remaining grid value. A constraint that vanishes after this step has zero coefficient at the visited coordinate and was already zero just before the step. Induction shows that every remaining zero constraint has zero coefficients on all visited coordinates. At the end such a constraint is identically zero. #h(1fr) $square$

#thm("Corollary 4 · triadGrid")[
With $4s$ linear labels, of which at most three involve any given coordinate, and a polynomial matrix with a nonsingular sample and the degree bound $d_0$ of Section 5, scales can be chosen in $K+1,...,K+G+1$ preserving rank and satisfying the two nonresonance conditions of Section 4.
]
*Proof.* Use all ordered differences $a-b$ and all ordered forms $a+b-c$, including repeated labels. At a fixed coordinate, at least $4s-3$ labels are inactive. With $q=4s$, the number of incident tests is at most
$ q^2 + q^3 - (q-3)^2 - (q-3)^3 = 144s^2-84s+18 <= 144s^2+12s . $
Adding $d_0$ gives at most $G$. Apply Lemma 3 and divide out the positive column denominators. #h(1fr) $square$

The determinant hypothesis is discharged by Section 5, before imposing nonresonance. This ordering matters. The matrix of isolated columns is defined for all independent scales. We equate it with the leading columns of the combined flow only after selecting the admissible tuple.
#pagebreak()
= 6.1. A common amplitude for several models
The polynomials used to select scales need only describe a single coefficient of the amplitude expansion. All higher coefficients may depend on the truncation. Here is the precise algebraic implication used to make the amplitude independent of that truncation.

#thm("Lemma 4a · commonCutoff")[
Keep the size, incidence and degree assumptions of Corollary 4. Let $P_(i j) (x_j)$ be the polynomial columns with a nonsingular sample. For each integer tuple $m$ and each member $a$ of a finite model set let $B^a (m,epsilon)$ be a matrix of real polynomials in $epsilon$. For every nonresonant tuple satisfying $m_j>K$ and $3m_j+(s+1)n<=N_"∗"$ assume
$ P_(i j) (m_j)=H_j (m) B^a_(i j) (m,0) $
for all entries and models. For prescribed integers $d_j>=0$ there is a tuple in the stated grid and a $delta>0$ such that the matrix with entries
$ epsilon^(d_j) B^a_(i j) (m,epsilon) $
is nonsingular in every model for every $0<epsilon<delta$.
]
*Proof.* Choose the tuple supplied by Corollary 4. By the column scaling rule its nonzero sampled determinant equals
$ (product_j H_j (m)) det B^a (m,0). $
Consequently every normalized determinant is nonzero at zero. Each has only finitely many real roots. Choose a positive endpoint at or below the smallest strictly positive root across all models, or use one if there is none. Multiplication by the nonzero amplitude powers preserves rank on the open interval. #h(1fr) $square$

In our application, the exponent is two for a pair and three for a triple. Here $H_j$ is the corresponding clearing polynomial raised to the power $s$.

Finiteness matters. For example, the scalar polynomials $1-a epsilon$ for all positive integers $a$ share a nonzero constant term but have zeros approaching zero. A claim about one common interval for infinitely many models therefore needs more than pointwise nonvanishing.
== Corollary 4b · cutoffFromRay
In Lemma 4a the nonsingular sample assumption may be replaced by the following entrywise limit. For some sample sequence $t(L)$, row factors $rho_i (L)$ and column factors $c_j (L)$, suppose the matrices
$ [rho_i (L) c_j (L) P_(i j) (t_j (L))]_(i j) $
converge to the two-block matrix of Section 5.1 with zero off-diagonal blocks and positive squared nodes distinct within each block. Then the conclusion of Lemma 4a holds. Indeed, the limiting determinant is nonzero by the two Vandermonde factorizations. Determinants preserve limits by the finite permutation formula. If every sample were singular, scaling rows and columns could only produce zero determinants. Apply Lemma 4a. #h(1fr) $square$
#pagebreak()
= 7. Truncation and the full PDE
Every subtree contributing to a leading column lies within square cutoff $3 max_i m_i+(s+1)n$. This follows from the singleton description in Section 5 and from the possible full pair sum $plus.minus e$. Thus for the selected tuple, every projection at or above $N_"∗"$ and the full PDE have the same leading coefficient in the determinant. Its power of $epsilon$ is $2s+3s=5s$. Its coefficient is nonzero.

All derivatives of individual coefficients through order $s$ use at most $s+1$ leaves, each either an initial coefficient or a forcing coefficient. Internal frequencies are bounded by that number times the largest initial or forced square frequency. In the differentiated quadratic moment the individual factors obey the same bound. Consequently the entire jet matrices stabilize for large cutoffs. Use the stabilization bound with $max_i m_i$ replaced by $K+G+1$ on the grid, or by the cutoff bound for every allowed tuple. This leaves only finitely many distinct jet matrices. Apply Lemma 4a to their normalized columns. On tuples outside the admissible set the unused matrices may be assigned arbitrarily. A single sufficiently small $epsilon>0$ works in all models. A common small phase neighborhood of full rank follows from continuity and finiteness.
== Uniform short-time regularity
Here are details justifying the full PDE step without any time-analyticity assumption. Use the Fourier norm
$ norm(w)_a = sum_k (1+|k|)^a |w_k|, quad a=2(r+1)+2 . $
The full space is a Banach algebra under convolution by submultiplicativity. The zero-mean Biot–Savart velocity $U$ is bounded in this norm. For the heat semigroup $S(t)$, the bound on $norm(nabla S(t))$ is a constant times $(nu t)^(-1/2)$ by maximizing $x exp(-nu t x^2)$. In divergence form the mild equation is
$ w(t)= S(t)w(0) + integral_0^t S(t-u) [f - op("div")(U(w(u))w(u))] thin dif u . $
Here $f$ is the vorticity forcing in (1). The divergence preserves zero mean. On a continuous-path ball of radius $R$, the nonlinear map has norm at most $C sqrt(T/nu) R^2$ and Lipschitz constant at most $2C sqrt(T/nu) R$. The forcing contributes at most $T norm(f)_a$. Choose $R$ larger than twice the initial bound and then a common small $T$. Cutting off the last time interval of length $delta$ bounds the discarded nonlinear tail by $O(sqrt(delta))$, giving continuity. Contraction yields common local solutions.

The coefficientwise evolution is continuous in the norm with two fewer weights. Integrating it there yields one strong derivative. The product rule iterates this argument, losing at most two weights per derivative, through order $r+1$. The estimates are uniform on the compact initial torus. Absolute convergence justifies (3), and the derivatives at zero agree with the finite-tree computation. The projected case follows directly from its polynomial ODE. Lemma 2 now proves Theorem 1. #h(1fr) $square$
#pagebreak()
= 8. Two complementary cutoff results
== 8.1. A linear cutoff away from exceptional viscosities
#thm("Proposition 5")[
Take $L=K+1$ and scales $m=L b$ for consecutive integers $10s <= b < 12s$. Use the first half for pairs and the rest for triples. Set all magnitudes to one. In each fixed projection $N >= 3L(12s-1)$ and the PDE, the conclusions on costs hold outside a set of at most $s(s-1)$ positive viscosities per model.
]
*Proof.* Only the designated pairs reach $e$. A signed relation among three horizontal magnitudes gives $a x + b y = c z$, with $a,b,c in {1,2,3}$ and $x,y,z$ in the scale band. Its width forces $a+b=c$. For $1+1=2$ the two positive-horizontal inputs have heights zero, their scale, or their scale minus $n$. Two nonzero heights exceed the receiving height. A single nonzero height cannot match, by the disjoint scales and $L>n$. For $1+2=3$ the first input must be horizontal, and matching heights forces the second and third scales equal. The horizontal sum fixes the first. Only the intended triples survive.

Order-$j$ phase rows have degree at most $j-1$ in $nu$, since pure heat gives no phase derivative. In the top coefficient there is one operation other than heat. Constant force alone gives no phase effect here. One interaction in $I$ has forced output and one contributing to $P$ lands on an occupied mode, so these top terms see no further projection. The leading matrix is block diagonal. By Section 5 the pair columns have factors $F(m)$ times successive polynomials in $q(m)$ of nonzero leading coefficient. The values $q(m)$ are distinct. The triple block has entries $C_j m^(2j)$. Thus the determinant has exact degree $s(s-1)$ and the root bound proves the assertion. #h(1fr) $square$

At a fixed order only finitely many projected jet matrices differ. A single viscosity outside a countable union of finite sets therefore works at every order, with data depending on the order.
== 8.2. Almost every phase on the chosen support
For fixed parameters a successful minor is a nonzero trigonometric polynomial in the active angles. It vanishes on a Lebesgue null set. Indeed consider one angle at a time and apply the one-variable polynomial root bound after multiplying by a power of its exponential. The exceptional parameter values on which all coefficients vanish form a null set by induction and Fubini. This gives generic rank on the selected phase torus. An invariant fluid distribution could concentrate on a different set.
#pagebreak()
= 9. A certificate on one square shell
#thm("Proposition 6")[
For the square Galerkin model $K=7$, $N=8$, $n=4$ the same conclusion on costs holds for $r=3,4,5,6$ at every positive viscosity on a single choice of powers. One phase center serves all these cases.
]
The following twenty modes and their conjugates have unit magnitudes. Other modes vanish. The entries in each row correspond to a fixed angle of zero or to one of the eight independent variables centered at $pi/2$.
#align(center)[
#table(columns:(auto,1fr),stroke:0.35pt+rgb("#b7c8ce"),inset:6pt,
  [*Angle*],[*Listed wavevectors*],
  [Zero],[$(8,-4),(8,-3),(8,-2),(8,-1),(1,8),(8,0),$  $(2,8),(8,5),(3,8),(8,6),(5,8),(8,7)$],
  [1 through 4],[$(-8,8),(-8,7),(-8,6),(-8,5)$],
  [5 through 8],[$(-7,8),(-6,8),(-5,8),(-3,8)$])]
*Computer-assisted proof.* Order the eight rows as the first four derivatives of $I$, then the first four of $P$. The initial tangent of each marked coefficient and its conjugate is $-1$. Apply (1) recursively, using ordinary time derivatives and the binomial product rule. Each order-$j$ row has viscosity degree at most $j-1$. Interpolate the entries first. Taking the determinant over the rationals yields degree 11, including exact cancellation of degree 12.

Let $D$ be this polynomial in the stated row and angle orders. For consecutive endpoints $a,b$ of the following list use the transform shown on the right,
$ 0,1/32,5/128,3/64,1/16,1/8,1/4 ; quad (1+x)^11 D((a+b x)/(1+x)). $
Use $D(1/4+x)$ for the final ray. All twelve coefficients of each of the seven transformed polynomials are strictly positive. Thus $D(nu)>0$ for every $nu>=0$. The balance transformation additionally requires $nu>0$. Every shorter row list is independent in the eight columns, so Lemma 2 applies. The selected columns for shorter orders may depend on viscosity. #h(1fr) $square$

The accompanying scripts #raw("shell_exact.py") and #raw("positive.py") reproduce every coefficient. The first chart in #raw("signproof.json") is the one above. The calculation uses conjugate symmetry and a formal replacement for the imaginary unit. At order four one phase derivative leaves at most five initial factors. The even part has degree at most two in the square of that unit, so three nodes suffice and a fourth checks consistency. The certificate is specific to this projection. Zero padding need not preserve its higher derivatives.
#pagebreak()
= 10. The price of additional moment information
Let $m=(E,Z,P)$ now denote initial moments. In this section the magnitudes can vary. Supply the low field and a free linear reading $L m$. Use a local patch on which the reading has a common value. Write $H=ker L$, let $u$ be the dimension of its projection onto the $E,Z$ coordinates, and put $v=dim H-u$. Thus $v$ is zero or one.
#thm("Proposition 7")[
On a suitable such family the sharp continuous dimension and the leading coefficient of $log_2 (1/h)$ in the finite cost are
$ d=2s+u+v, quad W=s(s+1)+r u+(r-1)v. $
]
*Proof.* Vary three positive magnitudes independently at distinct squared lengths. One triple suffices in Theorem 1, and lengths squared $80,128,73$ occur in Proposition 6. A magnitude $a$ contributes $a^2 (1/lambda,1,lambda)$. Its three derivative columns are independent by the Vandermonde identity. Phase derivatives of the moments vanish. Together with the phase minor this gives an invertible block triangular matrix and hence an open product in moments and higher output derivatives. Restrict to the affine moment slice. Initial values have mesh $h^r$ and the remaining slope coordinate has mesh $h^(r-1)$ by (3). The proof of Lemma 2 applies. #h(1fr) $square$

== Bounded errors in readings
For each fixed row $a$, supply a reported value of $a dot m$ with arbitrary error at most $c_a h^(alpha_a)$, where $c_a>0$ and $alpha_a>=0$. Both parties see the reports and the encoder sees the exact state. Append the three axes of weight zero to the reading list $A$. Let $B$ be the axes of weights $r,r,r-1$. Write $w(F)$ for the greatest total weight of three independent rows in $F$. The additional worst-case bit coefficient on the full product patch is
$ W=s(s+1)+w(A union B)-w(A). $

Indeed the centered slabs for $F$ have intersection volume comparable to $h^(w(F))$. Compare the maximum of the normalized rows to their Euclidean norm and apply Cauchy–Binet to the resulting Gram determinant. The squared minors have no cancellation. Fixing the central report gives the lower bound by dividing this volume by the maximal volume for one message, using $A union B$ and the higher-jet box. For the upper bound, relative to any compatible point all others lie in twice the centered $A$ body. Pack disjoint small translates of the $A union B$ body at compatible points until maximal. The doubled translates cover, and volume comparison gives the same exponent. Use one covering for each shared report and the meshes of Lemma 2 for the remaining derivatives. This is an application of an established weighted-rank calculation [8].
#pagebreak()
= 11. Relation to prior work and verification
== What the construction adds
Tran and Shepherd [1] discuss the balances for monochromatic forcing. Fourier phases and cascade direction have been studied directly by Benavides and Bustamante [5]. Low-mode determining forms [6] concern histories and long-run dynamics. Fourier control methods [7] use adjustable forcing. Here only initial phases vary, and the question is how much information reaches a finite list of derivatives of two scalar paths for fixed forcing.

The proof uses established ideas from functional observability [9], nonlinear approximation [2], polynomial nonvanishing [4] and weighted determinant exponents [8]. The particular claim is the realization of the full order-dependent rank on a family with fixed individual magnitudes and its information consequence. Earlier working calculations in this project allowed the unresolved magnitudes to vary. Those calculations alone cannot imply Theorem 1.
== Formal and computational scope
The Lean declarations #raw("PhaseGrid.sparseGrid") and #raw("PhaseGrid.triadGrid") prove Lemma 3 and Corollary 4 for real polynomial columns with the specified degree and nonsingular-sample hypotheses. They include the incidence count, determinant preservation and simultaneous exclusion of accidental linear and three-label relations. The declaration #raw("PhaseGrid.commonCutoff") proves Lemma 4a, including the shared interval of amplitudes. The Lean proof of Corollary 4b (#raw("PhaseGrid.cutoffFromRay")) also proves that the displayed limiting matrix is nonsingular and derives the sample condition. The Fourier expansions and bounds that yield its hypotheses are written arguments in Sections 4–5 and 7.

Separate Lean files prove Lemma 2a, the exact box counts and supporting identities. The included exact computations test small examples and supply the finite certificate. The Fourier expansion, its asymptotic limits, the PDE regularity argument, the inverse function and antipodal steps and the full sensor theorem are not formalized end to end. In particular, successful comparison of the selected declarations would certify only their specified mathematical scope.
== Provenance and limitations
The author directed the project. OpenAI Codex (GPT-6) developed and checked arguments, wrote computational and formal proofs and drafted the manuscript. Earlier QFON symbolic search experiments contributed exploratory fits and helped prioritize phase measurements. The candidate exponents predated those experiments. No learned assertion is a premise of the proofs.

The construction permits data of small amplitude and poor conditioning. It implies neither a practical solver speedup nor a dimension law for a statistically stationary turbulent distribution. Independent specialist review remains desirable.
#pagebreak()
= References
#set text(size:10.8pt)
#refline(1)[C. V. Tran and T. G. Shepherd. #link("https://www.math.ualberta.ca/~bowman/group/tran02a.pdf")[Constraints on the spectral distribution of energy and enstrophy dissipation in forced two-dimensional turbulence]. *Physica D* 165 (2002), 199–212.]
#refline(2)[R. A. DeVore, R. Howard and C. Micchelli. #link("https://gwern.net/doc/cs/algorithm/1989-devore.pdf")[Optimal nonlinear approximation]. *Manuscripta Mathematica* 63 (1989), 469–478.]
#refline(3)[J. Matoušek. #link("https://www.maths.ed.ac.uk/~v1ranick/papers/matousek1x.pdf")[Using the Borsuk–Ulam Theorem]. Springer, 2003. Chapter 2.]
#refline(4)[N. Alon. #link("https://web.math.princeton.edu/~nalon/PDFS/null2.pdf")[Combinatorial Nullstellensatz]. *Combinatorics, Probability and Computing* 8 (1999), 7–29.]
#refline(5)[S. J. Benavides and M. D. Bustamante. Triad phase dynamics determine cascade direction in two-dimensional turbulence. #link("https://arxiv.org/abs/2605.03049")[arXiv:2605.03049] (2026).]
#refline(6)[C. Foias, M. S. Jolly, R. Kravchenko and E. S. Titi. Navier–Stokes equations, determining forms, determining modes, inertial manifolds, dissipative dynamical systems. #link("https://arxiv.org/abs/1208.5134")[arXiv:1208.5134] (2012).]
#refline(7)[A. Agrachev and A. Sarychev. Controllability of 2D Euler and Navier–Stokes equations by forcing 4 modes. #link("https://arxiv.org/abs/math/0507365")[arXiv:math/0507365] (2005).]
#refline(8)[C. Geng, H. Sun and S. A. Jafar. Multilevel topological interference management. #link("https://arxiv.org/abs/1308.5434")[arXiv:1308.5434] (2013), Lemma 1.]
#refline(9)[A. N. Montanari, L. Freitas, D. Proverbio and J. Gonçalves. Functional observability and subspace reconstruction in nonlinear systems. *Physical Review Research* 4, 043195 (2022). #link("https://arxiv.org/abs/2301.04108")[arXiv:2301.04108].]
#v(13pt)
== Computational supplement
The repository includes deterministic rational and finite-field scripts. The first-center determinant uses all eight active columns. In four additional rational tests the isolated leading matrix agreed exactly with the corresponding mixed matrix. The following table records the order, forcing frequency, resolved cutoff, reciprocal viscosity and tested square cutoff. Each determinant was nonzero.
#align(center)[#table(columns:5,inset:(x:13pt,y:4pt),stroke:0.35pt+rgb("#b7c8ce"),
  [$r$],[$n$],[$K$],[$1/nu$],[$N$],
  [3],[1],[1],[1],[11],
  [4],[2],[2],[31],[54],
  [5],[4],[7],[37],[97],
  [5],[7],[7],[23],[109])]
