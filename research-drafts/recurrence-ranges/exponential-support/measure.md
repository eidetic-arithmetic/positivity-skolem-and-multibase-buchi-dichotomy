# From finite-precision comparison to a simultaneous exponential zero estimate

Research draft, 13 December 2026. Companion to [the minimum implicit system](support.tex).

**Dependency.** We use a specific lifting theorem. The application uses neither the assertion of complex Schanuel alone nor just the announced effective Zilber–Pink theorem. It uses the stronger intermediate statement about approximate periods.

The input is OpenAI, [*Effective Zilber–Pink for mixed Shimura varieties*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf), release of 11 December 2026, abbreviated ZP. Specifically we use the last sentence of Theorem 7.6(ii), with Definition 7.4 and the Kummer construction in §10.1. The existence result below only needs setting U. A separate computability addendum spells out the extra logical input in setting R.

**Follow-up.** [Separating isolated exponential zeros](separation.pdf) removes the isolation radius from the polynomial-value estimate by an additional finite projection argument. [Bounded quantifiers](alternation.pdf) develops the real decision consequence. The restricted statements here give shorter independent routes under the same gap input.

## 1. Uniform correction

Fix nonnegative integers $n,m$ and a rational $0<\alpha<1$. Put $\theta=2\pi i$ and write

$$
G(z,w)=(z_1,\ldots,z_n,e^{z_1},\ldots,e^{z_n},w_1,\ldots,w_m,\theta)
\qquad ((z,w)\in\mathbb C^{n+m}).
$$

All norms are maximum norms. At size $B\ge 2$ allow any finite system $F$ of integer polynomials on this space with total degrees at most $B$ and individual coefficient absolute values at most $e^B$. Take $B$ integral. There is no smoothness, square system, or rank assumption.

**Theorem.** There exists a positive integer $C=C(n,m,\alpha)$ with the following property. If $\|(z,w)\|\le B$, $t\ge B^C$ is an integer and

$$
\| F(G(z,w))\|\le e^{-t},
$$

there are $z',w'$ with

$$
F(G(z',w'))=0,\qquad
\| G(z',w')-G(z,w)\| < e^{-t^\alpha}.
$$

In particular, all the equations hold at the **same** nearby point. The assertion concerns complex zeros. A real approximate solution need not have a nearby real zero by this proof. The exponent $1$ in place of $\alpha$ would fail even for $F(w)=w^2$ at $w=e^{-t/2}$.

### The exact input we need

In a countably saturated enlargement take an infinite positive integer $u$ and ZP's standard precision exponent $g=\alpha$. A number of size $u^{o(1)}$ here means an upper bound by $u^\epsilon$ for every standard $\epsilon>0$. A complex number is moderate if its positive log modulus is at most $u^{g+o(1)}$. A negligible number is zero or has nonmoderate inverse. Thus a negligible number has modulus below $\exp(-u^{g+\epsilon})$ for **some** standard $\epsilon>0$. Residue equality means negligible difference. A low polynomial has subpower degree, coefficient field degree and logarithmic heights, as in ZP §7.4. We only need integer coefficients. Moderate values are preserved under evaluation of low polynomials at moderate points, and residue equality is preserved as well. This follows by expanding differences of monomials, since multiplying $u^{g+o(1)}$ by the degree still gives $u^{g+o(1)}$ and the number of variables is standard.

At a moderate point of the comparison graph (allowing a standard number of extra free coordinates), Theorem 7.6(ii) supplies another point **on the comparison graph**, with the same residue and with gap. Gap means that any low polynomial negligible there vanishes exactly there. A gap representative in the ambient affine space alone, as in Lemma 7.5, would be insufficient.

### Passing through the logarithm charts

Use $n$ copies of the Kummer path system on the multiplicative group with a separate Tate line. In path and loop coordinates its comparison matrix is

$$
\begin{pmatrix}1&0\\ \log y&\theta\end{pmatrix}.
$$

This is the system in ZP §10.1, including the two endpoint symbols at $y=1$. Its presentation in the sense of Definition 6.7 is supplied there by the smooth affine suspension $ab=(v-1)(v-y)$, $v\ne0$, on $y\ne1$, with the indicated Tate twist. The presentation is only required on a dense open. Direct sums on products are allowed. For level one may pull back by $y=s^4$ to trivialize the lattice modulo four. For $n=0$ just use a point and the Tate line.

Here are details of the size and branch issues. Use the product of projective lines for the compactification of the level cover. At zero and infinity use coordinates $s$ and $1/s$, respectively, and finitely many bounded angular sectors, with margins. On the remaining compact annuli use finitely many interior charts. Take product charts. The logarithmic frame above extends as a frame of the logarithmic connection, whose connection matrix is nilpotent times $dy/y$. Changing the Betti marking by a fixed integral matrix merely changes the linear formulas recovering the two periods. Given $|z_j|\le B=u^{o(1)}$, take $s_j=e^{z_j/4}$, so $s_j$ and its inverse have modulus at most $e^{B/4}$. These bounds also control the affine boundary inverses. On a chosen sector the path logarithm $\ell_j$ of $s_j^4$ has bounded imaginary part by the fixed branch convention, and real part $\Re z_j$. Hence

$$
z_j=\ell_j+k_j\theta,\qquad |k_j|=O(1+B),\quad k_j\in\mathbb Z.
$$

The integers may be nonstandard. Their logarithmic heights are low. All frame entries and inverse entries are moderate, since $\theta$ and its inverse have bounded modulus. The same is true of the free coordinates $w$. Include $s_j^{\pm1}$ as affine coordinates. Thus $G$ at this point is obtained by low polynomial substitutions in the graph coordinates. At the gap representative use the **same** integers $k_j$ in these substitutions. The continued marking still gives a logarithm, and the Tate line still gives $\theta$, so the resulting tuple really is $G(z',w')$. This avoids treating an unwound logarithm of unbounded imaginary part as a fixed sector branch.

### Proof of the theorem

If there were no exponent, select counterexamples for each successive positive integer exponent and pass to a nonprincipal ultrapower. Then $u=t$ is infinite and $B=u^{o(1)}$. The preceding construction gives a moderate graph point. Every member of the internal system after substitution is low, since its degree is $O(B)$ and expansion involves at most polynomially many initial monomials in fixed dimension with a logarithmic coefficient cost $O(B\log(2+B))$. Its value has modulus at most $e^{-u}$, negligible because $g<1$. At the single gap representative all these values are still negligible and hence zero. This holds even for an internal list of unbounded length, since a putative failing index would itself give a low polynomial. The substituted coordinates have negligible differences, so the stated strict distance bound holds. This contradicts the transferred counterexample. $\square$

## 2. Arithmetic consequences

**Isolated-value measure.** Set $\alpha=1/2$ and enlarge $C$ to at least two. Suppose $a=(z,w)$ of norm at most $B$ is a zero of $F\circ G$ with no other zero in the open ball of radius $e^{-B}$ about $a$. For **every** additional integer polynomial $P$ of size at most $B$,

$$
P(G(a))=0\quad\text{or}\quad |P(G(a))|>\exp(-B^C).
$$

Indeed, apply the theorem to the augmented system with $t=B^C$. The new zero must coincide with $a$ by isolation. Neither the multiplicity nor the conditioning of any Jacobian occurs. The isolation budget matters in this argument. We do not claim to compute it from an arbitrary system with a merely designated zero.

For one fixed isolated root take $B_0$ large enough for the system, location and isolation data. For every integer polynomial $P$ of degree $D$ and maximum coefficient modulus $H$, the lower bound for a nonzero value becomes

$$
\exp\!\left(-\big(B_0+D+\lceil\log(1+H)\rceil\big)^C\right).
$$

Thus any algebraically independent subtuple of $G(a)$ has a simultaneous algebraic independence measure, with no need to identify the subtuple beforehand to obtain the nonzero-value bound. Fixed algebraic constants in a presentation can be introduced among the free variables with their univariate integer equations. The chosen algebraic values are isolated and, after shrinking the radius, this adds no new local solutions. Finite nested exponents can be flattened by adjoining their arguments with the equations defining them. For example take $z_1=1$, $z_{j+1}=e^{z_j}$ for $j< n$. The augmented tuple contains the first $n$ iterated exponentials of 1. They are algebraically independent under complex Schanuel, by induction applying it to $1,e,\ldots,\exp^{\circ(n-1)}(1)$, whose rational independence follows from the preceding induction step. The numerical bound on nonzero polynomial values uses only the lifting input.

**How many bits can be necessary?** If $d\ge1$ coordinates $x$ are algebraically independent, take all polynomials of degree at most $D$ in them with coefficients in $\{0,\ldots,H\}$. Their $(H+1)^M$ values, $M=\binom{D+d}{d}$, are distinct in the complex disk of radius $R=MH\max(1,\|x\|)^D$. Subdivide its enclosing square into $k^2$ equal squares with $k=\lceil(H+1)^{M/2}\rceil-1$. Two values share a square, giving a nonzero difference polynomial of height at most $H$ with value bounded by $2\sqrt{2}R/k$. Taking $H=\lfloor e^D\rfloor$ shows that a power of the combined budget below $d+1$ is impossible for these tuples. This also prevents an exponent independent of dimension when using the preceding tower examples under Schanuel. It leaves a substantial quantitative gap.

**A finite observation test.** For an isolated root with certified size and isolation budget, enclose $P(G(a))$ to error less than $e^{-B^C}/4$. Comparison of the approximate modulus with $e^{-B^C}/2$ separates zero from nonzero, with slack for rounding the threshold. This describes information sufficient for the test. Computing that enclosure can be much harder than its bit length suggests.

For a version without an isolated root, fix $B,t$ as in the theorem. There is a finite test with two possible guarantees

* no zero with input norm at most $B-1$,
* a zero with input norm less than $B+e^{-t^\alpha}$.

Take a grid of rational complex tuples of norm at most $B$ covering the smaller box to mesh $\delta$ in maximum norm. Compute an upper bound $L\ge1$ for the Lipschitz constant of $F\circ G$ there and on the larger box by termwise differentiation, using $|e^{z_j}|\le e^B$ there. Choose $\delta<e^{-t}/(8L)$. Evaluate residual norms to error $<e^{-t}/8$. Accept a grid point if the approximation is less than a rational threshold strictly between $e^{-t}/3$ and $2e^{-t}/3$. A zero in the smaller region would yield an accepted point. Any accepted point gives the second guarantee by the theorem. This is a test with a region of overlap, and says nothing about arbitrarily remote zeros.

## 3. Computability and its precise qualification

The proof in U alone gives a finite exponent for each fixed dimension and rational $\alpha$. It supplies no numerical value. Here is the stronger conditional conclusion using ZP §§7.1–7.3. Assume the setting R assertion of Theorem 7.6(ii) for the indicated Kummer products with Tate line, in every countably saturated model of **one fixed finite true theory** as there, with standard presentations as specified in §7.3. Include the uniform facts about these products and charts used above as fixed true sentences. In particular they assert the path comparison, its extension across 1, the existence of the indicated presentations with their ordinary finite data for standard powers, and the elementary exponential estimates. The data for a standard power are products of a fixed finite record, with the same chart choices in each factor. No premise about the exponent sought here is included.

Apply ZP Lemma 7.1. The integer input codes $(n,m,\alpha)$, the witness variable codes $(B,t,F,z,w)$, and the admissibility formula asserts the size bounds and residual hypothesis with $t\ge1$. The increasing conclusion at integer $j\ge1$ is

$$
t<B^j\quad\text{or there exists a joint zero with the indicated strict distance bound.}
$$

If a witness failed this for every standard $j$ in one such model, $u=t$ would be infinite, $B=u^{o(1)}$, and exactly the argument of §1 in R would give the required zero in that model. The use of a nonstandard $k_j$ in the branch formula changes only the test polynomial, never the fixed geometric system. Thus the compactness and proof search of Lemma 7.1 give a computable choice of $C$ under this additional input. In detail, enumerate proofs of the universally quantified implication for successive candidate numerals by dovetailing. Failure for every numeral would give, by compactness using monotonicity, a model with one witness failing every standard bound, then a countably saturated elementary extension with that witness. Soundness gives validity for the first proved numeral.

This is a computability assertion relative to the stated fixed-theory hypothesis. We have not extracted a concrete axiom list from the preprint, implemented the proof search or obtained a usable numerical exponent. Simply importing a true asymptotic statement inside a nonstandard model would be inadequate, since its existential bound could be a nonstandard integer. The U proof, the stronger R input and any practical estimate should be evaluated separately.

## 4. Removing the isolation budget for triangular systems

There is a stronger estimate when each new unknown is fixed by a nonvacuous one-variable equation at its particular prefix. Reorder the coordinates so that $a_1,\ldots,a_N$ are successive unknowns, each either an exponential argument or a free coordinate. For each $j$ require a polynomial equation of the allowed size using only the prefix through $j$, its available exponentials and $\theta$. At the chosen solution, substitute the preceding coordinates and exponentials. Require that the resulting function

$$
f_j(v)=\sum_{k=0}^B p_{jk}(v)e^{kv},\qquad \deg p_{jk}\le B
$$

is not identically zero. For free coordinates only $k=0$ occurs. Neither simplicity of any root nor nonvanishing of any fixed coefficient throughout the preceding solution set is required.

**Theorem.** For fixed $n,m$, for solutions of norm at most $B$ of such triangular systems, the isolated-value bound in §2 holds with a uniform exponent and **without** an isolation budget. Moreover the distance to any distinct solution of the same equations is greater than $e^{-B^{C'}}$ for some uniform integer $C'$. This includes distinct branches of $v e^v=c$ for fixed nonzero integer $c$ within the indicated size bounds. The proof uses ZP Theorem 7.6(ii) in U, with the same R qualification as §3 for choosing exponents computably.

**Proof.** First work at any infinite scale $u$ with $B=u^{o(1)}$, now using $g=0$. Let $p$ be the comparison graph point encoding the solution. Choose the graph representative with gap as in §1. Its substituted tuple $a'$ is a solution negligibly close to $a$. We prove that $a'=a$ and that there is no second solution negligibly close to $a'$.

Induct over the unknowns. Suppose the preceding values at $a'$ and $a$ coincide. The specialized function $f=f_j$ is then the same for both. It solves the constant coefficient equation

$$
\prod_{k=0}^B (D-k)^{B+1} f=0,\qquad D=d/dv.
$$

Indeed each summand is killed by its own factor, and the factors commute. By uniqueness for the linear equation some derivative of order $r<(B+1)^2$ is nonzero at $a'_j$. Take the first one. This reasoning holds internally even for nonstandard $B$, by the uniform finite-order statement. The coefficient $c=f^{(r)}(a'_j)/r!$ has moderate inverse. To see this, differentiation corresponds to $\partial_v+Y\partial_Y$ at $Y=e^v$, or just $\partial_v$ for a free coordinate. Each step increases the logarithm of the coefficient norm by at most $O(\log(2+B))$ using the sum of absolute coefficients. The unscaled derivative therefore remains a low polynomial in the comparison coordinates after substitution. Apply gap, then use $\log(r!)=O(B^2\log(2+B))$.

On the unit disk about $a'_j$, the function is bounded by a moderate number $M\ge1$ by direct substitution, since all inputs have modulus at most $B+1$ and all exponentials at most $e^{B+1}$. The Taylor coefficients there are bounded by $M$ by Cauchy's estimate. For $0<|h|<1/2$ the tail after degree $r$ has modulus at most $2M|h|^{r+1}$. When $h$ is negligible this is strictly smaller than $|ch^r|$ because $M/|c|$ is moderate. Hence the two roots coincide. The same induction with any other negligibly close solution instead of $a$ proves the uniqueness claim.

If the nonzero-value estimate failed for every integer exponent $j$, take counterexamples and use $u=B^j$ along the ultrapower. The nonzero test polynomial value would be negligible, contradicting gap at the representative which gives exactly the original tuple. Failure of separation similarly gives a second negligibly close solution. For the R argument the witness is a system, a solution, and either a test polynomial or a second distinct solution. Failure for all standard $j$ permits a single infinite scale by countable saturation, choosing an internal $J$ greater than every standard integer at which failure still holds, and setting $u=B^J$. The same contradiction and Lemma 7.1 apply. $\square$

The last proof uses quantitative uniqueness at the gap representative. In several simultaneous variables a Jacobian may be singular there and isolatedness at the original point does not by itself give that quantitative statement at the representative. The argument does not remove the general isolation budget.
