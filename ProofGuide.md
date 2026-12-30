# Proof guide

This guide accompanies the Lean formalization of Teng Zhang, [*On the Stone–Weierstrass problem*](https://hexagonmath.org/2611.01252v1), Hexagon 2611.01252v1. The theorem numbers refer to that version. The [proof index](README.md#proof-index) links to the declarations in both source layouts.

## 1. The three results and their equivalence

The end of [Reflection.lean](SWStart/Reflection.lean) contains three equivalence theorems, each stated without additional mathematical hypotheses.

```lean
theorem main_iff_core : MainStatement.{u} ↔ SeparableCase.{u}
theorem local_iff_core : LocalStatement.{u} ↔ SeparableCase.{u}
theorem main_iff_local : MainStatement.{u} ↔ LocalStatement.{u}
```

[Results.lean](SWStart/Results.lean) proves all three statements, which are defined in [Basic.lean](SWStart/Basic.lean). We first explain the key lemma in the deduction of the main theorem from Proposition 4.2, then turn to the proof of the separable case. The guide also documents conditional results obtained while exploring the problem. Sections 3.18–3.41 cover the case without a trace used in the final proof.

## 2. An alternative proof of Lemma 5.1

The manuscript uses atomic central projections, support projections, and the Jordan decomposition to handle separation of pure states. The formalization slightly strengthens the distance condition imposed when choosing the separable subalgebra. This allows us to extend two states simultaneously and then use the right action of unitaries on the quotient to prove that the extensions are pure. We follow the order of dependencies in Lean.

### 2.1 Simultaneous approximation in two coordinates

Suppose the two algebras have a common identity, and let $q:A\to A/B$ be the quotient map. Since $A/B$ is separable and right multiplication by a unitary acts isometrically on the quotient, we can choose a countable family $D\subseteq\mathcal U(B)$ with the following property. For every $u\in\mathcal U(B)$ there is a sequence $r_n\in D$ such that, for every $x\in A$,

$$
\|q(xr_n-xu)\|\longrightarrow0.
$$

The proof first restricts the isometries to a countable dense set and selects a dense subfamily in the resulting countable product. The isometry property then extends the convergence to every point. See [RightAction.lean](SWStart/RightAction.lean).

Next, [Quotient.lean](SWStart/Quotient.lean) constructs a separable closed ∗-subalgebra $C_0$ with the same identity, containing $D$ and a prescribed initial set, such that $A=B+C_0$. Now equip $A\times A$ with the maximum norm. Take $\Delta B=\{(b,b):b\in B\}$ as the target subalgebra and start with $\Delta C_0$ and $(1,0),(0,1)$. Applying the separable hull construction of [Hull.lean](SWStart/Hull.lean) gives a subalgebra $T$. Set $C=\{x:(x,x)\in T\}$.

Since $C$ contains $C_0$, we have $A=B+C$. Both coordinate projections belong to $T$, so $C\times C\subseteq T$. Thus, for any $x,y\in C$ and $\varepsilon>0$, we can choose a single $b\in C\cap B$ such that

$$
\max(\|x-b\|,\|y-b\|)
 <\operatorname{dist}((x,y),\Delta B)+\varepsilon.
$$

Setting $x=y$ recovers the distance equality needed in the manuscript. Together with $A=B+C$, this shows that the natural map $C/(C\cap B)\to A/B$ is a surjective isometry. See [Pairs.lean](SWStart/Pairs.lean) for `pair_hull` and `pair_preserves`.

### 2.2 Simultaneous extension

Let $f,g$ be states on $C$ that agree on $C\cap B$. Define

$$
\ell(x,y)=\tfrac12(f(x)+g(y)),\qquad
p(x,y)=\operatorname{dist}((x,-y),\Delta B).
$$

Apply the simultaneous approximation from the preceding step to $(x,-y)$. Since $f(b)=g(b)$, we can rewrite $\ell(x,y)$ as $(f(x-b)+g(y+b))/2$, which gives $|\ell(x,y)|\leq p(x,y)$. The Hahn–Banach theorem yields an extension $H$ that still satisfies $|H|\leq p$. It is a contraction and $H(1,1)=1$, so it is a state. Set

$$
F(x)=2H(x,0), \qquad G(x)=2H(0,x).
$$

Both functionals are positive and unital, and they extend $f,g$, respectively. Since $p(b,-b)=0$, we have $F|_B=G|_B$. This is `pair_state_extension`.

### 2.3 Mean-square separation of distinct pure states

Suppose $f\ne g$ and both states are pure. On $C\times C$ take the GNS representation of the positive functional $(x,y)\mapsto f(x)+g(y)$. Restrict it along the diagonal embedding of $C$ to obtain a representation $\pi$. Write $v=[(1,0)]$ and $w=[(0,1)]$, and let $K=\overline{\pi(C)(v+w)}$.

The subspace $K$ is reducing. Suppose that the component of $v$ in $K^\perp$ is a nonzero vector $t$. Then the component of $w$ in that subspace is $-t$. Since both original vector states are pure, each nonzero component in the orthogonal decomposition must yield the original state after normalization. But $t$ and $-t$ define the same vector state, a contradiction. Thus $v\in K$.

Consequently, for every $\varepsilon>0$ we can choose $c\in C$ satisfying both inequalities

$$
\sqrt{\|f((1-c)^*(1-c))\|}<\varepsilon,\qquad
\sqrt{\|g(c^*c)\|}<\varepsilon.
$$

We require neither that $c$ be a projection nor that its norm satisfy a uniform bound. See [Vectors.lean](SWStart/Vectors.lean) for `pure_vector_split`, `vector_in_diagonal_closure`, and `pure_selector`.

### 2.4 Recovering purity from the right action

Fix $u\in\mathcal U(B)$ and the sequence $r_n$ from the first step. Set $y_n=u^*(r_n-u)$. Since the two states agree on $B$,

$$
|(F-G)(x)|\le 2\|q(x)\|.
$$

Fix $c$ from the previous step before choosing $n$. Applying the approximation for the right action to $x=c^*u^*$ gives $(F-G)(c^*y_n)\to0$. The Cauchy–Schwarz inequality also gives

$$
|F(y_n)|\le |(F-G)(c^*y_n)|
 +\left(\sqrt{\|F((1-c)^*(1-c))\|}+
 \sqrt{\|G(c^*c)\|}\right)\|y_n\|.
$$

Together with $\|y_n\|\le2$ and
$\operatorname{Re} F((r_n-u)^*(r_n-u))\le2|F(y_n)|$, this makes the mean-square error arbitrarily small. The code uses the existence of an approximant for each prescribed error bound directly.

Suppose $F=aM+bN$, where $a,b>0$ and $a+b=1$. Restricting to $C$ and using the purity of $f$ gives $M|_C=F|_C$. The Cauchy–Schwarz inequality for states and the domination of the first summand by the convex combination give

$$
a|M(r_n-u)|^2\le \operatorname{Re}F((r_n-u)^*(r_n-u)).
$$

Since $r_n\in C$, letting the error tend to zero gives $M(u)=F(u)$. The unitaries of $B$ span it over the complex numbers, and $A=B+C$, so $M=F$. This proves that $F$ is pure. Interchanging the two states proves that $G$ is pure as well. Since $B$ separates pure states, $F=G$, contradicting $f\ne g$. See [Norming.lean](SWStart/Norming.lean) and [Reflection.lean](SWStart/Reflection.lean).

## 3. Proof of Proposition 4.2

### Main steps

- [Irreducible.lean](SWStart/Irreducible.lean) shows that every nonzero vector is cyclic when the commutant consists of scalars. It constructs an intertwiner $T$ from a dominated functional and uses the fact that $T^*T$ is scalar to prove that every unit vector induces a pure state.
- [Restriction.lean](SWStart/Restriction.lean) considers a unitary $U$ in $\pi(B)'$. The unit vectors $v$ and $Uv$ induce pure states that agree on $B$ and hence on $A$. Polarization gives $U^*\pi(a)U=\pi(a)$. Since the unitaries linearly span the commutant, the restriction of the representation remains irreducible.
- [WeakBall.lean](SWStart/WeakBall.lean) takes the closure of the image of the contractions in the product space of matrix coefficients. Tychonoff’s theorem gives compactness, and the Riesz representation theorem ensures that every point of the closure still consists of the matrix coefficients of a contraction.
- [Graph.lean](SWStart/Graph.lean) uses strong continuity on vectors and continuity of matrix coefficients on the unit ball in the weak operator topology to show that the commutation relation has a closed graph. Projecting the closed set where a strict inequality fails along the compact factor gives the required openness.
- [MatrixTests.lean](SWStart/MatrixTests.lean) fixes a unit vector $e$. For pairs $x,y$ from a dense set and any positive tolerance, use the test functional
  $g_{x,y}(T)=\langle y,Tx\rangle-\langle e,Te\rangle\langle y,x\rangle$.
  If every corresponding open set is dense, the Baire category theorem gives a point at which all the tests vanish simultaneously. Its commutant therefore consists entirely of scalars.

### 3.1 The space of extensions of a representation

[Envelope.lean](SWStart/Envelope.lean) fixes a representation of $A$, denoted by $\rho$, and considers all representations agreeing with it on $B$. For each $a$, divide the corresponding operator by $\|a\|+1$ to place it in the unit ball with the weak operator topology. The closure of these representations in the product of the balls is compact. Each point of this compactification determines a unital, adjoint-preserving linear contraction with prescribed values on $B$.

On this space, [ExtensionSpace.lean](SWStart/ExtensionSpace.lean) uses the defect

$$
\operatorname{Re}\langle x,\Phi(a^*a)x\rangle-\|\Phi(a)x\|^2.
$$

This quantity is nonnegative. At a point where it vanishes, convergence of the weak operator coefficients and the second moments suffices for strong convergence on the vector in question. If it vanishes for all $a,x$, multiplicativity passes to the limit. When $A,H$ are separable, it suffices to test on countable dense sets, so the actual representations form a dense $G_\delta$ set. This proves `Xset_baire` in Lean. The rest of the argument requires only the Baire property.

### 3.2 Diagonal uniqueness for Lemma 2.1

The result used below is `unique_of_determining` in [DiagonalUniqueness.lean](SWStart/DiagonalUniqueness.lean). Fix a representation $\pi$ and an increasing sequence of algebras $D_n$. Each level contains a finite orthogonal resolution of the identity $P_{n,i}$ and lies in the linear span of these projections. The projections commute with $\pi(A)$. The maximality condition in [DoubleCommutant.lean](SWStart/DoubleCommutant.lean) is called `Determining`. It says that if $T$ commutes with $\pi(A)$ and every $D_n$, and $Z$ commutes with every $D_n$, then $T$ commutes with $Z$. On a separable Hilbert space, [FactorRepresentation.lean](SWStart/FactorRepresentation.lean) proves the existence of the required resolutions in `spectral_diagonal` by choosing a maximal commuting family of projections, passing to a countable subfamily, and refining successively. Given these geometric conditions and separation of pure states, the only point of the compactification that commutes with every level is $\pi$. The proof does not assume uniqueness of extension or take the theorem of Sakai cited in the manuscript as an axiom.

1. For each test element $a$, [Probe.lean](SWStart/Probe.lean) considers the positive element

   $$
   R(a,c,z)=(1-c^*)^*(1-c^*)+
     \big(c(a-z1)\big)^*c(a-z1).
   $$

   Suppose a state $f$ can make $f(R)$ arbitrarily small for each element of a dense test set. Then $f$ is pure. Indeed, if $f$ has a convex component $g$ of positive weight, the same errors tend to zero for $g$. Cauchy–Schwarz gives $g(c)\to1$ and $g(ca)\to g(a)$, and we also have $g(ca)-z g(c)\to0$. Thus the same sequence of scalars $z$ converges to both $f(a)$ and $g(a)$.
2. [ProbeCover.lean](SWStart/ProbeCover.lean) fixes an element and a tolerance and forms the compact set of pairs of states that agree on $B$ but differ by at least the tolerance on the chosen element. By `pure_vs_state` in [PureRestriction.lean](SWStart/PureRestriction.lean), the first state of every such pair fails to be pure. Thus, given finitely many choices of $(c,z)$ for each test, one can select finitely many tests from the countable family above to cover all these pairs. [Weighted.lean](SWStart/Weighted.lean) recasts this estimate in terms of unnormalized vectors, treating the zero vector separately.
3. On $H\oplus H$, [TwoVector.lean](SWStart/TwoVector.lean) projects onto the closure of the diagonal orbit of a pair of vectors. All four entries of the projection commute with the original algebra. This yields simultaneous approximation of the action of a bicommutant element on two vectors. By taking orthogonal complements in the underlying real Hilbert space, [MixedApprox.lean](SWStart/MixedApprox.lean) shows that, for given $x,y$, one can approximate $Z^*x$ and $Zy$ simultaneously.
4. [StepAlgebra.lean](SWStart/StepAlgebra.lean) uses step operators and step vectors. At every sufficiently fine level, a step operator acts on each block as some $\pi(c)$, and a step vector is a scalar multiple of the corresponding component of $x$ on each block. The coefficients come from fixed finite sets. Using maximality, [DoubleCommutant.lean](SWStart/DoubleCommutant.lean) shows that the orthogonal projection $Z$ onto the closure of the step vectors belongs to the bicommutant of the step operator algebra. Approximate $Z\pi(a)x$ by a step vector $y$, then use a step operator $T$ to approximate the two required vectors simultaneously. This gives

   $$
   \|x-T^*x\|^2+\|T(\pi(a)x-y)\|^2\le\delta .
   $$

   At every sufficiently fine level, this quantity is exactly the sum of the test errors on the blocks $P_{n,i}x$. See `piece_energy` and `resolution_of_maximal`.
5. [Resolve.lean](SWStart/Resolve.lean) allocates the error tolerances for all tests in advance according to a geometric series. After choosing a finite subcover, it realizes all the selected tests at a single level of refinement. Summing the bounds over the blocks and letting the total error budget tend to zero gives equality of all vector quadratic forms. Complex polarization then yields equality of the operators.

### 3.3 Steps following diagonal uniqueness

Some of the earlier files listed below retain proofs that assume the existence of a specified decomposition by isometries. Section 3.5 explains how the current proof eliminates this assumption.

- [Lock.lean](SWStart/Lock.lean) uses compactness for decreasing families of closed sets to turn uniqueness into control of neighborhoods at a finite level. Given a neighborhood, every other representation commuting with a sufficiently fine level belongs to that neighborhood.
- [Shift.lean](SWStart/Shift.lean) and [Moving.lean](SWStart/Moving.lean) start with isometries $u,w$ in the commutant whose ranges are orthogonal and complementary, and assume $(w^n)^*x\to0$. They construct the coordinate isometries $w^nu$ and then move the first coordinate so that it converges strongly to the identity. [Amplification.lean](SWStart/Amplification.lean) proves density of the countable amplifications by solving countably many intertwining equations simultaneously in the compactification. The coordinate ranges must be pairwise orthogonal.
- [OrbitDensity.lean](SWStart/OrbitDensity.lean) matches two decompositions $v_i,w_i$ to form the unitary $\sum_i v_iw_i^*$. Given a diagonal decomposition on the countable amplification, the neighborhood control above implies that the unitary orbit of the fixed representation is dense.
- [Transfer.lean](SWStart/Transfer.lean) uses unitary conjugation and uniqueness to show that every operator commuting with both $\rho(B)$ and all levels of the diagonal algebra also commutes with $\pi(A)$. [Transport.lean](SWStart/Transport.lean) proves that unitary conjugation preserves the compactification, diagonal uniqueness, and decompositions by isometries. [Flatness.lean](SWStart/Flatness.lean) transfers the finite-level flatness estimate for one fixed representation to its entire dense orbit.
- [Assembly.lean](SWStart/Assembly.lean) shows that, given pairwise disjoint extensions and isometries in the commutant, every off-diagonal block of an operator in the commutant of the resulting direct sum vanishes. Hence the range projections are central. The file also proves that two representations are disjoint if the images of the same net converge weakly to $I$ and $0$ respectively.
- [Diagonals.lean](SWStart/Diagonals.lean) and [Blocks.lean](SWStart/Blocks.lean) use compactness to choose a finite level that controls both the neighborhood and the test errors. A central block decomposition then gives a suitable representation in the open set. The Baire category theorem yields a representation with scalar commutant, contradicting the result on irreducibility under restriction obtained from separation of pure states.

### 3.4 A concrete diffuse factor arising from a proper inclusion

In the state space of $A\times A$, [ExtremePair.lean](SWStart/ExtremePair.lean) considers the compact convex set defined by $F(b,-b)=0$ for all $b\in B$. A proper inclusion first gives a self-adjoint element at positive distance from the subalgebra. The Hahn–Banach theorem and the extreme point theorem yield an extreme point $F$ of this set for which some $a$ satisfies $F(a,-a)\ne0$. Take the cyclic representation of $F$, denoted by $\pi$, and set $\sigma(a)=\pi(a,a)$. If $\sigma(a)$ belonged to $\sigma(B)''$ for every $a$, we could approximate its action on two vectors simultaneously, contradicting the nonzero antidiagonal coefficient. See [Strict.lean](SWStart/Strict.lean).

[CommonCenter.lean](SWStart/CommonCenter.lean) and [CentralRestriction.lean](SWStart/CentralRestriction.lean) compress by central projections of $\sigma(B)''$. Diagonal uniqueness first transfers the required commutation relations to $\sigma(A)$. Extremality and cyclicity then rule out nontrivial central projections. [Half.lean](SWStart/Half.lean) and [ProjectionCommute.lean](SWStart/ProjectionCommute.lean) show that an operator commuting with every projection of the algebra commutes with the whole algebra. Thus [FactorReduction.lean](SWStart/FactorReduction.lean) proves that the center consists only of scalars.

Suppose $P=\sigma(B)''$ contains a nonzero projection $p$ satisfying $p\sigma(b)p\in\mathbb C p$ for every element of the subalgebra. Then every unit vector in $pH$ induces a pure state on $B$. The proof treats $p$ as an operator in the bicommutant and uses simultaneous approximation of an operator and its adjoint to meet the purity criterion. Uniqueness of extension and polarization give $p\sigma(a)p=p\rho(a)p$, where $\rho$ is any extension with the same restriction. Replacing $a$ by $bac$ and using the fact that $p$ has central support one gives $\rho=\sigma$. Yet the proper inclusion yields a distinct, unitarily conjugate extension. See [AtomicCorner.lean](SWStart/AtomicCorner.lean), [FullSupport.lean](SWStart/FullSupport.lean), and the theorem `proper_diffuse_factor` in [Diffuse.lean](SWStart/Diffuse.lean).

This construction by itself establishes only that $P$ is a diffuse factor. It neither establishes that $\sigma(A)''$ is a factor nor identifies this bicommutant with the entire algebra $L=A^{**}c$ of the manuscript. Below we prove the required results for the concrete representation.

### 3.5 Avoiding maximal abelian subalgebras of product type

[Copies.lean](SWStart/Copies.lean) realizes the countable amplification coordinatewise on $\ell^2(\mathbb N,H)$. In [SlotShift.lean](SWStart/SlotShift.lean), the isometry $u$ sends coordinate $i$ to coordinate $2i$, and $w$ sends it to coordinate $2i+1$. The two ranges are orthogonal and span the entire space. The powers $w^{*n}$ eventually annihilate every finitely supported vector, and the uniform norm bound gives strong convergence to zero. Thus `copies_shift_model` supplies the required pure shift for every countable amplification.

Given a finite decomposition $P_i$, choose isometries $u_n,v_n$ with orthogonal complementary ranges such that $u_n$ converges strongly to the identity. Choose a further decomposition $E_i$ in which every block is equivalent to the identity. Define

$$
Q_{n,i}=u_n P_i u_n^*+v_n E_i v_n^*.
$$

The range of each new block contains the range of at least one isometry. [Absorb.lean](SWStart/Absorb.lean) proves that the block is equivalent to the identity. The relation $Q_{n,i}u_n=u_n P_i$ and the contractivity of projections give strong approximation, including when $P_i=0$. See [Dilate.lean](SWStart/Dilate.lean) and [Approx.lean](SWStart/Approx.lean) for details.

[Stable.lean](SWStart/Stable.lean) and [StableSets.lean](SWStart/StableSets.lean) test commutation on compact spaces. If no point of the excluded set commutes with every projection of the original decomposition, the same holds eventually for the new decompositions. This applies both to the complement of a prescribed open neighborhood and to contractions whose coefficient tests exceed the threshold. Thus `orbit_dense_shift` proves orbit density using only the shift and the diagonal uniqueness already established. [ShiftDensity.lean](SWStart/ShiftDensity.lean) meets the two finite conditions simultaneously, assembles disjoint extensions, and applies the Baire category theorem. This argument eliminates the hypothesis `ProductDiagonals` from the earlier modules.

### 3.6 From orthogonal central projections to disjoint extensions

Let $C=\sigma(B)$, suppose $C''$ is a factor, and let $p\in C'$ be a nonzero projection. Using the fact that the commutant is a factor and an argument by central support, [Detection.lean](SWStart/Detection.lean) first shows that for every nonzero vector $x$ there is an $a\in C'$ with $pax\ne0$. A countable subcover yields a sequence $t_i\in C'$ satisfying $pt_i=t_i$ whose kernels have trivial intersection.

The sequence of isometries with orthogonal ranges in [Stack.lean](SWStart/Stack.lean) sends the countable amplifications of these operators into mutually orthogonal coordinates. Choosing strictly positive coefficients so that the series converges absolutely in norm gives an injective operator $T$ whose range lies in the range of the amplification of $p$ and which commutes with the amplification of $C$. In [Polar.lean](SWStart/Polar.lean), set $S=(T^*T)^{1/2}$ and extend the map $Sx\mapsto Tx$ from its dense domain to an isometry. Projection absorption then yields an isometry whose range projection is exactly the amplification of $p$. See [CopiesFull.lean](SWStart/CopiesFull.lean).

For this isometry $v$, [CentralCompression.lean](SWStart/CentralCompression.lean) defines the compressed representation $a\mapsto v^*\pi(a)v$. Centrality makes the compression multiplicative. Any intertwiner between two compressed representations can be embedded back into $\pi(A)'$. If the corresponding central projections are orthogonal, the embedded operator must vanish. Thus [CentralSupply.lean](SWStart/CentralSupply.lean) uses `disjoint_of_central` to deduce the existence of a family of disjoint representations from the existence of central projections. The entire construction takes place on the countable amplification of the same restriction.

### 3.7 Constructing disjoint extensions from nonseparability of the vector functionals

An alternative argument uses the set of vector functionals of all extensions,

$$
\mathcal V_\sigma=\{a\mapsto\langle x,\pi(a)x\rangle : \pi|_B=\sigma|_B,\ x\in H\}\subseteq A^*.
$$

Here $x$ need not be a unit vector. Suppose we have already chosen finitely many extensions $\pi_i$. Let $W$ be the norm-closed linear span of all their matrix coefficients. Since $H$ is separable and the matrix coefficients depend continuously on the vectors in the dual norm, $W$ is separable. If $\mathcal V_\sigma$ is nonseparable, we can choose $\rho,x$ such that $\omega_x\circ\rho\notin W$.

Let $M$ be the closed linear span of the ranges of all intertwiners from the representations $\pi_i$ to $\rho$. If $x\in M$, the intertwining relations would imply $\omega_x\circ\rho\in W$, a contradiction. Thus the projection onto $M^\perp$ is nonzero, commutes with $\rho(A)$, and annihilates all intertwiners from the previously chosen representations. [EscapingCorner.lean](SWStart/EscapingCorner.lean) proves this assertion. [EscapingCut.lean](SWStart/EscapingCut.lean) handles amplification and compression, and [Nonseparable.lean](SWStart/Nonseparable.lean) uses induction on finite families to obtain disjoint families of arbitrary finite size from nonseparability.

If $\mathcal V_\sigma$ is separable, [NormPoint.lean](SWStart/NormPoint.lean) uses closed preimages of closed balls in the dual norm, a countable dense set of vectors, and the Baire category theorem to obtain a common point of norm continuity for all vector functionals. This establishes the continuity conclusion of Lemma 3.1 in the manuscript without using its assertion that the entire algebra $L$ is a factor.

### 3.8 Consequences of a common continuity point for factor representations

[Separator.lean](SWStart/Separator.lean) and [DisjointDistance.lean](SWStart/DisjointDistance.lean) need only a strictly positive uniform lower bound. Given disjoint representations and two unit vectors, take the central projection $p$ onto the first summand of the two-block direct sum. Apply the mixed two-vector approximation to $4p$ to obtain $z$. The bounds

$$
c=(1+z^*z)^{-1},\qquad \|c\|\le 1,\qquad \|cz^*\|\le 1
$$

turn an approximation with no norm constraint into a separation estimate for the states in the dual unit ball. The norm distance between the two vector states is at least $1/4$. The optimal constant $2$ is unnecessary here.

[NormOrbit.lean](SWStart/NormOrbit.lean) uses orbit density in the space of extensions of the same amplified restriction. If two extensions of infinite multiplicity were disjoint, we could choose a point from each orbit so that the two functionals for the same vector were both at distance strictly less than $1/8$ from their common value at the continuity point. This contradicts the preceding lower bound. [CutMultiplicity.lean](SWStart/CutMultiplicity.lean) shows that central compression preserves infinite multiplicity.

[FactorPoint.lean](SWStart/FactorPoint.lean) shows that a nontrivial central projection for any extension on the original space would produce two disjoint extensions of infinite multiplicity on the amplified space. Thus, if the amplified space has a common continuity point, the bicommutant of every extension on the original space is a factor. [TwoSteps.lean](SWStart/TwoSteps.lean) also proves that any two such extensions admit a nonzero intertwiner. These statements quantify over the given concrete representation spaces. They make no assertion that these spaces realize every normal representation of the entire corner cut out by the central support in the bidual.

### 3.9 Uniqueness of linear contractions

[Contractive.lean](SWStart/Contractive.lean) extends the uniqueness result of Section 3.2 to any linear map satisfying $\|F\|\le1$ and $F(b)=\sigma(b)$ on the subalgebra. For nonzero $x$, consider $a\mapsto\langle x,F(a)x\rangle/\|x\|^2$. Since $1\in B$, this functional takes the value one at the identity and is contractive, hence is a state. The weighted error estimates for finite diagonal decompositions still apply.

If $F(A)\subseteq\sigma(B)''$, then $F(a)$ automatically commutes with all projections of the decomposition, so $F(a)=\sigma(a)$. This contradicts the proper inclusion. The result is the concrete representation version of Lemma 2.3 needed in the manuscript. The theorem `retract_rigidity` does not construct $F$.

### 3.10 Three earlier conditional approaches

[TwoSteps.lean](SWStart/TwoSteps.lean) gives the proof that splits into cases according to whether $\mathcal V_{\sigma^{(\infty)}}$ is separable in the dual norm.

| Case | Earlier argument | Current status |
|---|---|---|
| Norm separable | `small_fiber_factors` gives a common continuity point, factoriality on the original space, and nonzero intertwiners. Given $F$, `retract_rigidity` rules out proper inclusion. | This approach requires the map $F$ in `RetractionStep`. Where the manuscript’s type $\mathrm{III}_1$ argument by contradiction applies, it can also rule out the corresponding hypotheses directly. |
| Norm nonseparable | `large_fiber_disjoint` gives arbitrarily large finite families of disjoint extensions. Once flatness holds, `dense_of_shift` and `contradiction_of_shift` complete the Baire category argument by contradiction. | Section 3.12 rules out this case by a different argument. |

The project retains two other earlier approaches.

[CenterFlat.lean](SWStart/CenterFlat.lean) follows the approach via orthogonal central projections. For each finite size $m$, `CenterStep` requires an extension of the fixed amplified restriction whose commutant has $m$ nonzero mutually orthogonal projections in its center. The extension may depend on $m$.

In [Dichotomy.lean](SWStart/Dichotomy.lean), the theorem `main_of_rigidity_flat` reduces the problem to two tasks.

- **Flatness.** Given `FactorInputs`, find an extension $\rho$ of the fixed amplified restriction such that $\tau=\rho^{(\infty)}$ satisfies the condition `AbelianFlat` in [SmallChain.lean](SWStart/SmallChain.lean). More precisely, given a commuting family in $\tau(A)'$ closed under adjoints, a unit vector $e$, vectors $x,y$, and a tolerance $\epsilon>0$, there must be a unitary $w$ commuting with $\tau(A)$ such that every contraction $T$ in the family simultaneously satisfies $|\langle w^* y,T w^* x\rangle-\langle w^* e,T w^* e\rangle\langle y,x\rangle|<\epsilon$. Choosing an appropriate representation is part of this task.
- **Rigidity.** Once a flat extension is available, `norm_branch_of_flat` proves norm separability of the vector functionals, gives a common continuity point, and rules out arbitrarily large families of central projections. The conditional theorem calls the remaining rigidity requirement `RigidityStep`. Starting in Section 3.11, the final proof proceeds by controlling extensions directly.

These statements give sufficient conditions for particular approaches. They quantify over every representation satisfying `FactorInputs`, a stronger requirement than imposing the conditions only on specially chosen witnesses. A later proof that requires a particular witness can pass it directly to `central_flat_obstruction` or `norm_branch_of_flat`. The formalization does not assume that these sufficient conditions hold.

### 3.11 Eliminating the retraction hypothesis in the presence of a tracial vector

[AfterTrace.lean](SWStart/AfterTrace.lean) supplies a complete argument by contradiction for part of the separable case. If the given countable amplification admits a unit vector $x$ for which $b\mapsto\langle x,\sigma^{(\infty)}(b)x\rangle$ is a tracial state on all of $B$, the proper inclusion cannot occur. The earlier proof in this file takes two explicit hypotheses. We eliminate `LargeFlatStep` below.

**The fiber of extensions.** First choose a unit vector $x$ in the space of the original representation $\sigma$. Set $\phi(b)=\langle x,\sigma(b)x\rangle$ and write

$$
F_\phi=\{f\in A^*:\|f\|\le1,\ f|_B=\phi\}.
$$

Since $\phi(1)=1$, every functional in this set is a state. Each $f\in F_\phi$ has a cyclic representation $(\tau,K,y)$. The following steps do not require $\phi$ to be tracial.

1. In [MatchVector.lean](SWStart/MatchVector.lean), equality of the two vector states on $B$ gives an isometric isomorphism from $\overline{\sigma(B)x}$ to $\overline{\tau(B)y}$. Extending it by zero on the orthogonal complement gives a partial isometry $w$ that intertwines the two actions of $B$.
2. [MatchFactor.lean](SWStart/MatchFactor.lean) proves that $\tau(B)''$ is also a factor. Let $p$ be a central projection in it. The earlier diagonal uniqueness result shows that it commutes with $\tau(A)$. If both $w^*pw$ and $w^*(1-p)w$ are nonzero, factoriality of $\sigma(B)'$ gives $T\in\sigma(B)'$ such that $w^*(1-p)wTw^*pw\ne0$. This contradicts the fact that $p$ commutes with $wTw^*$. Since $y$ is cyclic for $A$, we conclude that $p=0$ or $p=1$.
3. In [Between.lean](SWStart/Between.lean) and [AmplifyMatch.lean](SWStart/AmplifyMatch.lean), the amplifications of $w^*w$ and $ww^*$ are each equivalent to the identity. This gives a unitary equivalence between the two amplified restrictions, so we can transport $\tau^{(\infty)}$ to the space of $\sigma^{(\infty)}$. In [Matching.lean](SWStart/Matching.lean), `all_vector_extensions` proves $F_\phi\subseteq \mathcal V_{\sigma^{(\infty)}}$. This inclusion holds for the entire fiber, so `SmallFiber` suffices to give the required norm separability.

**Fixed points.** When $\phi$ is a tracial state, $u\in\mathcal U(B)$ acts by $f\mapsto f(u^*\,\cdot\,u)$ on $F_\phi$. The proof in [WeakFibre.lean](SWStart/WeakFibre.lean) verifies that the fiber is weak-star compact and convex and that the action is isometric. First choose a minimal nonempty compact convex invariant set $D$, then a minimal nonempty compact invariant subset $K$ of it. The Baire category theorem gives a point of norm continuity on $K$. By minimality and compactness, $K$ admits a finite cover by norm balls of arbitrarily small radius. See [MinimalSet.lean](SWStart/MinimalSet.lean).

Suppose $K$ has norm diameter $d>0$. Starting with a finite cover by balls of radius $d/2$ and repeatedly taking midpoints in $D$, we obtain a point whose distance from every point of $K$ is at most some $r<d$. The points in $D$ satisfying all these inequalities form a nonempty weak-star compact convex invariant set, which by minimality must equal $D$. This would imply $d\le r$. The proof in [Radius.lean](SWStart/Radius.lean) and [WeakFixed.lean](SWStart/WeakFixed.lean) dispenses with Haar averaging. Thus [TraceCentral.lean](SWStart/TraceCentral.lean) gives a state extension $f$ satisfying $f(ba)=f(ab)$ for $b\in B,\ a\in A$.

**Compression and retraction.** For the state $f$ obtained above, take a cyclic representation $(\tau,K,y)$ and let $q$ be the orthogonal projection onto $\overline{\tau(B)y}$. If $T=T^*$ commutes with both $\tau(B)$ and $q$, then $Ty$ belongs to this closed subspace. The centrality identity gives

$$
\|\tau(b^*)y-Ty\|=\|\tau(b)y-Ty\|.
$$

Approximating $Ty$ by $\tau(b_n)y$ thus controls the adjoints at the same time. Substituting into the centrality identity and passing to the limit gives $\langle Ty,\tau(a)y\rangle=\langle y,\tau(a)Ty\rangle$. Replacing $a$ by $b^*ac$ and then using density and approximation by projections, we find that $q\tau(a)q$ commutes with every operator commuting with both $\tau(B)$ and $q$. See [TraceAction.lean](SWStart/TraceAction.lean).

On the amplified space, choose an isometry $v$ commuting with $\tau^{(\infty)}(B)$ such that $vv^*=q^{(\infty)}$. Checking the matrix entries individually gives

$$
F(a)=v^*\tau^{(\infty)}(a)v\in\tau^{(\infty)}(B)'',\qquad \|F\|\le1,\qquad F(b)=\tau^{(\infty)}(b).
$$

This step is verified in [CornerLift.lean](SWStart/CornerLift.lean). The proof in [TraceBranch.lean](SWStart/TraceBranch.lean) transports the proper inclusion for $\sigma$, via amplification and unitary equivalence, to another extension on this space and rules it out using `retract_rigidity`. Finally, in [AfterTrace.lean](SWStart/AfterTrace.lean), `small_copies` shows that a further amplification preserves `SmallFiber`, so it suffices to have a tracial vector on the countably amplified space.

### 3.12 Ruling out nonseparability in the dual norm

In [TwoSteps.lean](SWStart/TwoSteps.lean), `LargeFlatStep` is defined as an implication. The earlier result `large_fiber_disjoint` uses `FactorInputs` and `¬ SmallFiber` to produce a family of disjoint extensions after a further amplification. We show below that this family leads to a contradiction. This proves the implication without having to establish `AbelianFlat` for general factors.

**Choosing test vectors.** For the representation $\tau$ obtained after this amplification, write $R=\tau(B)'$ and $P=R'$. Since $P$ is diffuse, we can choose a nontrivial projection $p$ in it. Put $Z=2p-1$ and consider

$$
\mathcal N=\{x:\langle Zx,x\rangle=0\},\qquad g_x(T)=\langle Zx,Tx\rangle.
$$

If $T\in R$, then $T$ preserves $pH$ and $(1-p)H$. For any vectors $u,v$ of equal norm, one from each subspace, we have $u+v\in\mathcal N$. If all such $g_{u+v}(T)$ vanish, comparing the quadratic forms on the two subspaces and polarizing shows that $T$ is scalar. This is `sign_scalar` in [Sign.lean](SWStart/Sign.lean).

**Fixing an open neighborhood.** The finite decomposition and strong approximation results above give isometries $v_i$ in $R$ whose range projections $e_i=v_iv_i^*$ are pairwise orthogonal and sum to the identity. Every extension for which these projections are reducing lies in the given neighborhood. Write $D=R\cap\{e_i\}'$. In [Adapted.lean](SWStart/Adapted.lean), the set $G$ consists of vectors $y$ admitting such an extension $\pi$ and a family $F$ of pairwise commuting reducing projections such that $g_y$ vanishes on $R\cap F'$. Both $F$ and $\pi$ may depend on $y$.

The set $G$ is closed under complex scalar multiplication. Moreover, if $s,t\in D$ are isometries with orthogonal complementary ranges and $y,z\in G$, then $sy+tz\in G$. The proof in [Exchange.lean](SWStart/Exchange.lean) starts from the identities

$$
a^*Za+b^*Zb=0,\qquad a^*Zb+b^*Za=0
$$

for $a,b\in P$. It uses the range projection of the difference of the two embeddings $sv_i,tv_j$ to prove $sv_i ax+tv_j bx\in G$. The commutation condition makes the two diagonal matrix entries equal and the two off-diagonal entries equal, so the two identities above cancel all the terms.

**A common upper bound for the quadratic forms.** If the quadratic form of a self-adjoint operator $Y\in D'$ is nonpositive on $G$, its compressions $Y_i=v_i^*Yv_i\in P$ satisfy the pairwise estimate defined in [PairBound.lean](SWStart/PairBound.lean) as `PairBound`. The theorem `pair_domination` gives a single $\ell\in\mathbb R$ such that $Y_i\le\ell Z$ for all indices. To argue by contradiction, suppose that for every $\ell$ some $Y_i-\ell Z$ has a positive direction. First cut out a projection $r$ in the positive spectrum, then subdivide according to the sign of $rZr$. If $rZr=0$, taking $(a,b)=(r,0)$ contradicts the pairwise estimate. The two remaining cases give two nonempty open sets covering the real line, so they must intersect. At a point of intersection, normalize the positive and negative corners and use an element linking the two nonzero corners in the factor, together with positive square roots, to construct a pair $a,b$ as above. The resulting sum of quadratic forms is strictly positive, again contradicting the pairwise estimate. The spectral cuts and compressions are carried out in [PositiveSlice.lean](SWStart/PositiveSlice.lean) and [BlockBound.lean](SWStart/BlockBound.lean). It follows that the quadratic form of $Y$ is also nonpositive on $\mathcal N$.

**Separation and density.** If $x\notin\overline G$, define
$g(v,y)=2\operatorname{Re}\langle v,y\rangle-\|y\|^2$.
The proof in [GraphSplit.lean](SWStart/GraphSplit.lean) uses weak compactness to obtain $b$ and $c$ satisfying $\|b\|^2\le c=\operatorname{Re}\langle x,b\rangle<\|x\|^2$ and $g(x,y)\le c$ for every $y\in G$. The projection onto the graph of $rT$ gives a new pair of isometries. The first converges strongly to the identity, so passing to the limit as $r\to0$ gives

$$
g(Tx,y)\le \operatorname{Re}\langle Tx,Tb\rangle\le\|T((x+b)/2)\|^2
\quad (T\in D,\ y\in G).
$$

Taking $y=0$ shows that the map $T((x+b)/2)\mapsto Tx$ is bounded with norm at most two. Extending it by continuity and setting it equal to zero on the orthogonal complement gives $w\in D'$. In [AdaptedApprox.lean](SWStart/AdaptedApprox.lean), `separate_join` uses this operator to construct $Y=ww^*-1$, whose quadratic form is nonpositive on $G$ and strictly positive at $x$. Together with the common upper bound, this proves $\mathcal N\subseteq\overline G$.

**Returning to the space of extensions.** In [LargeBranch.lean](SWStart/LargeBranch.lean), `dense_balanced` first approximates balanced vectors by vectors in $G$ and then enlarges the corresponding families of projections to maximal families. A countable decomposition, together with nested compact sets, control of neighborhoods, and the family of disjoint extensions, shows that the extensions for which $g_x$ is uniformly small on the unit ball of the commutant form a dense set. The proof of `sign_point` applies the Baire category theorem to obtain an extension whose commutant consists only of scalars. By `irreducible_restriction`, the commutant of its restriction must also consist only of scalars, contradicting the multiplicity of the amplification. Thus `exclude_supply` rules out the family of disjoint extensions, and `forced_small` proves that `FactorInputs` implies `SmallFiber`. This argument does not invoke `NoTraceStep`.

### 3.13 From a global trace to a trace on a corner

Write $\tau=\sigma^{(\infty)}$, $P=\tau(B)''$ and $R=\tau(B)'$. Fix a unit vector $x$ and let $q$ be the orthogonal projection onto $\overline{\tau(B)x}$. For arbitrary $T\in qRq$ and $S\in R$, `RightTrace` requires
$\langle x,TSx\rangle=\langle x,STx\rangle$.
Lean expresses the corner condition by requiring that the ranges of both $T$ and $T^*$ lie in the cyclic subspace.

In [Obstruction.lean](SWStart/Obstruction.lean), `TracialCorner` requires only a projection $p\in P$ such that $px=x$ and $x$ induces a trace on $pPp$. We allow $p\ne1$. The proof of `right_of_left` uses operators in $pPp$ to approximate $Tx$, controls the adjoints simultaneously by the trace identity, and passes to the limit to obtain `RightTrace`.

For a given vector state of the restriction, the set of all state extensions is weak-star compact and convex. Its norm separability follows from `all_vector_extensions` and `forced_small`. The proof in [FibreCentre.lean](SWStart/FibreCentre.lean) constructs a common fixed point for continuous nonexpansive involutions of this set. When two vectors in the cyclic subspace induce the same restricted state, [RightTrace.lean](SWStart/RightTrace.lean) uses the trace condition on the right to approximate the desired transformation of vectors by contractions from $B$. The limit of $f\mapsto f(b_n^*\,\cdot\, b_n)$ realizes a reflection on the set of state extensions.

In the cyclic representation of this fixed point, [RightBranch.lean](SWStart/RightBranch.lean) uses the reflections to prove that the compressed operators commute with all operators in the corresponding corner. After amplification and transport back to the original space, we can apply `no_proper_via_copies`. Thus `exclude_trace_corner` rules out every such corner with a tracial vector under `FactorInputs`. This result alone does not give a vector realization of a trace on an abstract semifinite factor in the prescribed amplified representation.

### 3.14 Two quantitative consequences of a common point of continuity

**A single vector that works uniformly.** Let $\pi$ be an extension of the amplified restriction at which all vector functionals are norm continuous. For each unit vector $x$ and each $\varepsilon>0$, the theorem `controlled_vector` in [Control.lean](SWStart/Control.lean) gives a unit vector $y$ and a number $\delta>0$ such that the following implication holds simultaneously for every extension $\rho$ and every $a\in A$.

$$
\|a\|\le1,\quad \|\pi(a)x\|<\delta
\quad\Longrightarrow\quad \|\rho(a)y\|^2<\varepsilon.
$$

The proof first approximates a vector functional in the dual norm by a finite sum in which the extension for each summand can be chosen independently. It then combines a family of counterexamples $a_i$ into a single positive contraction $1-(1+\sum_i a_i^*a_i)^{-1}$. This step allows both $y$ and $\delta$ to be fixed before choosing $\rho,a$.

**The exact norm for orthogonal supports.** Suppose that $\pi_i,\rho_i$ both agree with $\tau$ on $B$. Assume that the vectors $x_i$ satisfy `SeparatedSupports`. This means that for each $i$ there is a projection $p_i\in P$ fixing $x_i$ and annihilating all the other $x_j$. Then for $f_i(a)=\langle x_i,\pi_i(a)x_i\rangle-\langle x_i,\rho_i(a)x_i\rangle$ we have

$$
\left\|\sum_i f_i\right\|=\sum_i\|f_i\|.
$$

The proof in [OrthogonalWidth.lean](SWStart/OrthogonalWidth.lean) establishes this identity directly on $A$. By countable amplification, `approach_projection` approximates $p_i$ simultaneously on a given finite family of vectors using elements of the form $d=(1+c)/2$ with $c\in B$ a contraction. The result `combine_contractions` shows that if $a,b$ are both in the unit ball, then

$$
d^*ad+(1-d)^*b(1-d)
$$

also belongs to the unit ball. The proof of `separate_tests` uses this expression repeatedly to combine the test elements chosen separately for each block, preserving the upper bound at each step. Finally, `real_test` uses complex phases to approximate the dual norm, yielding `orthogonal_norm`. The theorem `partition_distance` gives the version for direct sum representations needed in Section 3 of the manuscript.

### 3.15 Rigidity under centralizing decompositions and its scope

In [Centralizing.lean](SWStart/Centralizing.lean), `CentralizingDiagonal` requires that an extension $\pi$ admit a sequence of successively finer finite decompositions that determine the extension, with the projections $e_i$ at every level satisfying
$\langle x,e_i T x\rangle=\langle x,T e_i x\rangle$ for all $T\in R$ and a single unit vector $x$. The result `spectral_diagonal` already gives decompositions determining the extension. Sections 3.18–3.27 describe how to establish the centralizing condition.

If $e_i=v_iv_i^*$ for isometries $v_i\in R$ with complementary ranges, set $x_i=v_i^*x$. The centralizing condition gives $\langle T x_i,x_j\rangle=0$ for $T\in R$ and $i\ne j$. Hence the orthogonal projection onto $\overline{R x_i}$ belongs to $P$ and satisfies the required support condition. For decompositions given without isometries, `approx_ranges` approximates the finite decomposition and the identity operator simultaneously, and `transport_centralizer` ensures that transporting the vector by the same isometry preserves the centralizing condition.

By `lock_centralizer`, near a point of norm continuity all the vector functionals of extensions assembled along this decomposition lie in a single small ball. Suppose that for every unit vector there are two such functionals at distance at least $\delta>0$. Normalize the components and choose a pair of extensions separately for each one. By the identity in the previous section and $\sum_i\|x_i\|^2=1$, the distance between the assembled functionals is at least $\delta$, a contradiction. Thus `narrow_vectors` gives

$$
\forall\delta>0\ \exists y,\quad \|y\|=1,\quad
\forall\pi_1,\pi_2\text{ extending }\tau|_B,\quad
\|\omega_y\circ\pi_1-\omega_y\circ\pi_2\|<\delta .
$$

In [Reach.lean](SWStart/Reach.lean), `UniformReach` requires that for each target $x$ and tolerance $\epsilon>0$ there be a bound $M>0$ such that for every unit vector $y$ we can choose $U\in\mathcal U(R)$ and $b\in B$ with $\|b\|\le M$ and $\|\tau(b)Uy-x\|<\epsilon$. The theorem `move_test` shows that this transformation multiplies the bound on the distance between vector functionals by at most $M^2$. Once $x,\epsilon,M$ are fixed, choosing $\delta$ sufficiently small allows `reach_rigidity` to conclude that all extensions coincide. This contradicts `changed_by_unitary`. The theorem `reach_of_products` also shows that density of every orbit of $\mathcal U(P)\mathcal U(R)$ on the unit sphere suffices for `UniformReach`.

Thus, for the manuscript’s treatment of type $\mathrm{III}_1$, the norm identity on finitely many orthogonal blocks and the contradiction argument using continuity have both been formalized for concrete representations. To follow this approach, one would still need to construct a centralizing decomposition at a continuity point from the actual hypotheses and prove either a suitable uniform approximation property or a lower bound on the width of the fiber. The new proof from Section 3.18 onward dispenses with this lower bound. The other cases without a trace use the retraction constructed starting in Section 3.18. The project assumes none of these existence results. The theorem `obstruction_conditions` lists necessary conditions for a counterexample, and `no_trace_iff_main` gives an equivalence. Neither theorem alone implies the main theorem.

### 3.16 From homogeneity of states to approximation of vectors

The files [StateDistance.lean](SWStart/StateDistance.lean) and [Homogeneity.lean](SWStart/Homogeneity.lean) reduce the two conditions of the previous section to questions about families of projections and vector states, respectively.

For the first condition, `CentralizingFamily` requires only a maximal pairwise commuting family of reducing projections for $\pi$, denoted by $F$, and a single unit vector $x$ for which all these projections satisfy the centralizing identity. The proof of `diagonal_of_family` extracts a countable subfamily and constructs finite decompositions. The projections in each decomposition commute with both $\pi(A)$ and $F$, so by maximality they too belong to $F$. Thus the centralizing identity for $x$ holds at every level. A maximal family obtained by Zorn’s lemma alone need not retain this property.

For the second condition, `HomogeneousStates` requires only that for states on $P=\tau(B)''$ represented by unit vectors $x,y$ and for every tolerance $\epsilon>0$, there be a unitary $V\in P$ such that

$$
|\langle x,ax\rangle-\langle Vy,aVy\rangle|\le\epsilon\|a\|\qquad(a\in P).
$$

The proof uses a quantitative version of the separation argument in Section 3.12. Let $G$ satisfy `JoinClosed`. If the distance from $x$ to $G$ is at least $d>0$, then `quantitative_join` gives $T\in D'$ satisfying

$$
\|T\|\le2,\qquad \|Tz\|^2\le\|z\|^2\quad(z\in G),\qquad
\|Tx\|^2\ge\|x\|^2+3d^2/4.
$$

Specifically, take $D=R$ and $G=\{c U V y: c\ge0,\ U\in R,\ U^*U=1\}$. Testing the state inequality above at $a=T^*T$ with $\epsilon=d^2/8$ rules out the lower bound $d$ on the distance. After normalization, `iso_from_states` gives an isometry $U\in R$ such that $\|UVy-x\|<2d$. The proofs of `finish_column` and `near_iso` use shifts in the countable amplification to approximate this isometry in the strong operator topology by unitaries in $R$. Since $P$ and $R$ commute, we obtain `products_of_states` and can then apply Section 3.15.

Under approximate homogeneity of states, `no_centralizing_family` rules out the following possibility. At a given extension, the map assigning to each extension its vector functional for a fixed vector is norm continuous, and a maximal commuting family of reducing projections for the given extension centralizes the state of that same vector. The proof of `retraction_of_homogeneity` applies this result at a common point of continuity and deduces `HasRetraction` under the two existence hypotheses above. This argument explicitly uses approximate homogeneity of states. A later proof dispenses with this hypothesis.

### 3.17 Constructing a retraction from an isometry and centralizing projections

This gives an independent sufficient condition. Let $\tau=\sigma^{(\infty)}$ and $R=\tau(B)'$. Assume there is a unit vector $x$ cyclic for $\tau(B)$ and a family $S$ of projections in $R$ such that every $p\in S$ centralizes the vector state induced by $x$ on $R$. Assume further that there is an element $w\in R$ satisfying

$$
w^*w=1,\quad ww^*\in S,\quad w S w^*\subseteq S.
$$

We also require that every operator commuting with $S,w,w^*$ commute with all of $R$. This condition is expressed precisely by `ShiftGeneration` in [ShiftMean.lean](SWStart/ShiftMean.lean). Together with cyclicity and centralization, these conditions define `CyclicShift` in [CyclicShift.lean](SWStart/CyclicShift.lean). The projections in $S$ need not commute with one another.

**Constructing the initial map.** The set of extensions of the restricted state $\phi=\omega_x\circ\tau|_B$ is separable in the dual norm. Take the common fixed point $f$ of Section 3.13 and realize it as a vector state on an amplification. By `match_inner` and the cyclicity of $x$, we obtain an isometric intertwiner $v$. Compression gives

$$
F(a)=v^*\pi(a)v,\qquad \|F(a)\|\le\|a\|,\quad F(b)=\tau(b)\quad (b\in B).
$$

For $p\in S$, the reflection $U=1-2p$ preserves the vector state on $R$. By matching vector states on $R$ and applying `approach_unit`, we obtain a sequence of contractions from $B$ whose action on $x$ approximates that of $U$. The theorem `invariant_compression` shows that $vx$ and $vUx$ induce the same state extension. The proof of `cyclic_commute` applies this equality to $b^*ac$ and then uses cyclicity to show that $F(a)$ commutes with $U$, hence also with $p$.

**Eliminating the remaining generator.** Define

$$
G_k(a)=(w^k)^* F(a) w^k,\qquad
L_n(a)=\frac{1}{n+1}\sum_{k=0}^n G_k(a).
$$

Since $w S w^*\subseteq S$, each term still commutes with $S$. Since $w\in R$, each term also extends $\tau|_B$. On a product of operator balls with the weak operator topology, `weak_limit_maps` fixes an ultrafilter extending the cofinite filter on the natural numbers. Taking limits along this same ultrafilter in every coordinate yields a linear contraction $L$. The identity

$$
w^*L_n(a)w-L_n(a)=\frac{G_{n+1}(a)-G_0(a)}{n+1}
$$

implies $w^*L(a)w=L(a)$. Since $L(a)$ commutes with $ww^*$, it then commutes with both operators $w,w^*$. The generation condition now gives $L(a)\in\tau(B)''$. These steps are verified in `shifted_mean` and `retract_from_shift`. Finally, `exclude_cyclic_shift` invokes the earlier rigidity theorem to rule out this class of counterexamples.

**Scope of the proof.** The theorem `remaining_obstruction` combines the results on tracial corners, the cyclic generation condition, homogeneity of states, and families of projections centralizing a common vector state. It describes a situation that any counterexample must avoid. The final proof does not require all representations without a trace to satisfy these additional conditions. The general semifinite crossed product in the manuscript cannot be treated directly as an instance of `CyclicShift`, which also requires a specific cyclic vector and generators. The project introduces no axioms for these structural hypotheses.

### 3.18 Uniqueness of vector functionals by averaging over reflections

The following sections develop a different proof. Let $\tau=\sigma^{(\infty)}$, let $R=\tau(B)'$, and let $X$ be the space of representations extending $\tau|_B$. For a unit vector $x$, write $f_\rho(a)=\langle x,\rho(a)x\rangle$. Throughout this section, assume that $\pi\in X$ is a point of norm continuity of $\rho\mapsto f_\rho$ and that a sequence of successively finer projection decompositions determines $\pi$. Assume also that every projection at every level centralizes the vector state of $x$ on $R$.

**Preserving a lower bound on the distance.** For each projection $p$ in one of the decompositions, put $U=1-2p$. Then $U$ belongs to $R$, and $Ux$ and $x$ induce the same vector state on $R$. We can therefore choose $b_j\in B$ with $\|b_j\|\le1$ and $\tau(b_j)x\to Ux$. The commutation relation also gives $\tau(b_j)Ux\to x$. Applying contractivity in the dual norm to the maps $a\mapsto b_j^*ab_j$ and passing to the limit gives

$$
\|f_\rho-f_\pi\|\le \|f_{U\rho U^*}-f_\pi\|.
$$

Thus, if the vector functional of some extension is at distance $r>0$ from that of $\pi$, the set $Y$ of extensions for which this distance is at least $r$ is nonempty and invariant under all these reflections. This is the case of `reflection_distance` in [ReflectionMeans.lean](SWStart/ReflectionMeans.lean) in which the reflection commutes with $\pi$.

**Finite averages and passage to the limit.** Starting with the representations in $Y$, `Blends Y` allows finitely many operations of taking the midpoint of two maps. At level $n$, successively replace $F$ by $(F+UFU^*)/2$ for the reflections at that level. Each step makes the map commute with the current projection while preserving commutation with the preceding ones. Denote the resulting map by $G_n$. A pointwise weak operator limit is a linear contraction that agrees with $\tau|_B$ and commutes with the projections at every level. By `contract_diagonal`, it equals $\pi$.

**Recovering representations from averages.** [ReflectionClosure.lean](SWStart/ReflectionClosure.lean) uses the following real affine function of $F$.

$$
L(F;a,v)=\|\pi(a)v\|^2-2\operatorname{Re}\langle\pi(a)v,F(a)v\rangle
 + \operatorname{Re}\langle v,F(a^*a)v\rangle .
$$

When $F=\rho$ is a representation, this expression equals $\|\pi(a)v-\rho(a)v\|^2$. For any finite set of tests, sum $L$ over the tests and then work back through the successive midpoints, each time choosing the endpoint with the smaller sum. This produces a representation in $Y$ whose total error is no greater than that of the average. At the limit the total error is zero. Directing the approximations by the finite test sets and the desired accuracy gives $\pi\in\overline Y$, contradicting norm continuity. Hence `centralizing_diagonal_unique` shows that all the $f_\rho$ coincide.

**Ruling out constancy.** If all the $f_\rho$ coincide, we may compare $\tau$ with its conjugate by any reflection in $R$. Let $q$ be the projection onto $\overline{\tau(B)x}$ and consider first the reflections that commute with $q$. Taking matrix coefficients of $b^*ac$ shows that the image compressed to this corner lies in the corresponding bicommutant. The results `corner_retract` and `no_proper_via_copies` rule out proper inclusion. This proves `varying_extensions` and hence `exclude_centralizing_family`. Neither `HomogeneousStates` nor `UniformReach` enters the argument.

### 3.19 From one common point of continuity to all extensions

[ColumnTransfer.lean](SWStart/ColumnTransfer.lean) and [AllPoints.lean](SWStart/AllPoints.lean) study intertwiners between arbitrary extensions. Let $\pi$ be a common point of continuity, let $\rho$ be another extension, and suppose that $\rho(a)T=T\pi(a)$. Scale $T$ to be a contraction and put $S=(1-T^*T)^{1/2}$. Choose isometries $s,t$ in $R$ with complementary ranges. Then $V=sT+tS$ is an isometry.

Approximate $V$ strongly by unitaries $u_n$ in $R$. Let $W(r)$ be the direct sum of $r$ and $\pi$ with columns $s,t$. As $n\to\infty$ and $r\to\rho$, we have

$$
u_n^* W(r)(a)u_n\longrightarrow \pi(a)
$$

pointwise in the strong operator topology. The proof uses the product filter for the two indices. The common continuity property and an estimate for perturbations of vectors give norm convergence of $\omega_{Vx}\circ W(r)$. This functional equals $\omega_{Tx}\circ r+\omega_{Sx}\circ\pi$. Subtracting the second term gives the required continuity at the vector $Tx$.

Polarizing separately in the vectors and the intertwiners gives the mixed matrix coefficients for vectors in the ranges of any two intertwiners. The orthogonal projection onto the closed linear span of the ranges of all intertwiners is central. The existence of a nonzero intertwiner and factoriality force this projection to be the identity. The result `dense_links` and the uniform estimates in the vector variables now yield `every_extension_continuous`. The required factoriality and the existence of a nonzero intertwiner after amplification follow by amplifying once more and applying `small_copies`. Thus `FactorInputs` suffices to give this continuity at every extension.

This argument dispenses with the projection comparison in Section 3 of the manuscript, where a maximal abelian subalgebra admitting a conditional expectation is transferred to a distinguished point of continuity.

### 3.20 Constructing an extension from projections for the restricted representation

The theorem `extension_on_levels` in [RestrictionExtension.lean](SWStart/RestrictionExtension.lean) starts directly from a sequence of successively finer finite projection decompositions for $\tau|_B$. Assume that a shift model is available and that the decompositions satisfy `Determining`. At each level, approximate the projections using `approx_full` and then assemble an extension. If the closed subset of the compactification consisting of maps that commute with the projections at this level were empty, applying `stable_neighborhood` to the empty open set would contradict the existence of the extension just constructed. These nonempty closed sets decrease with the level, so they have a common point $p$. Write $F$ for the map it defines.

**Multiplicativity.** At this stage $F$ represents a point of the compactification. To establish multiplicativity we must show that

$$
s(a,x)=\operatorname{Re}\langle x,F(a^*a)x\rangle-\|F(a)x\|^2=0.
$$

If the restriction of a state $f$ to $B$ is pure, the unique extension property and irreducibility of the restriction imply that for every $a$ and every $\varepsilon>0$ there exists $b\in B$ with $f((a-b)^*(a-b))<\varepsilon$. For states that fail this approximation condition, `approximation_cover` extracts finitely many tests by compactness and the criterion for purity.

For general $x$, `slack_estimate` gives $s(a,x)\le\operatorname{Re}\langle x,F((a-b)^*(a-b))x\rangle$. The theorem `weighted_slack` bounds this defect in terms of the finite tests above. The defect is additive over the orthogonal decomposition at each level. Applying `resolution_of_maximal` to the restricted representation makes the errors in all the tests simultaneously as small as desired, which gives `resolved_slack`. By `mem_Xset_iff`, the point $p$ therefore corresponds to a genuine ∗-representation.

Suppose, then, that $R$ contains a maximal family of pairwise commuting projections, all of which centralize the same vector state. We can first construct an extension compatible with this family and then apply Sections 3.18 and 3.19 to obtain a contradiction. This is `exclude_restriction_family`. It requires no prior assumption that the commutant of any extension contains a prescribed family of projections.

### 3.21 Reduction to a concrete factor with a separating vector

Apply the GNS construction to the state of a unit vector in the restricted representation, and denote the resulting cyclic representation by $\theta$. Its commutant $M$ is again a factor, and the cyclic vector is separating for $M$. Matching the vector states gives a coisometric intertwiner $w$ satisfying $ww^*=1$. These facts enter `diagonal_from_cyclic_factor` in [SeparatingFactor.lean](SWStart/SeparatingFactor.lean) and `pull_masa` in [CornerMASA.lean](SWStart/CornerMASA.lean), respectively.

Suppose $M$ has a maximal abelian ∗-subalgebra $D$ and a unit vector $y$ such that $\langle y,dTy\rangle=\langle y,Tdy\rangle$ for $d\in D$ and $T\in M$. Pull back each projection $e$ in $D$ to $w^*ew$, and extend the resulting family to a maximal commuting family of projections for the restricted representation. Each projection $p$ in the enlarged family commutes with $w^*w$, and $wpw^*$ commutes with every projection in $D$. Using spectral projections, `masa_projection_test` shows that $wpw^*\in D$. The result `corner_center` then shows that every projection in the enlarged family centralizes the vector state of $w^*y$. We can now apply the preceding section.

### 3.22 Realizing a normal state as a single vector state

The theorem `realize_amplified` in [VectorRealization.lean](SWStart/VectorRealization.lean) is of independent operator-theoretic interest. Suppose $R=C'$ on $H$ has a separating unit vector $v$, and let $y\in H^{(\infty)}$. Then there exists $u\in H$ with $\|u\|=\|y\|$ such that

$$
\langle u,a u\rangle=\langle y,a^{(\infty)}y\rangle\qquad(a\in R).
$$

Let $z$ be the image of $v$ in coordinate zero. Maximize $\operatorname{Re}\langle Ty,z\rangle$ over the unit ball of the commutant of $R^{(\infty)}$. Weak operator compactness gives a maximizer. Left multiplication by the projection onto coordinate zero preserves the maximum, so we may assume that $Ty$ is supported in that coordinate.

Put $S=(1-T^*T)^{1/2}$. If $Sy\ne0$, the separating property gives density of $C''v$. We can then choose a coordinate and a contraction $U$ in the commutant such that $d=\operatorname{Re}\langle USy,z\rangle>0$. For every $t>0$, the operator

$$
\frac{T+tUS}{1+t^2}
$$

is again a contraction in the commutant. Maximality gives $d\le t\operatorname{Re}\langle Ty,z\rangle$, a contradiction on letting the parameter tend to zero. Thus $T^*Ty=y$, and we may take $u$ to be the zeroth coordinate of $Ty$. The argument applies to arbitrary vectors in the countable direct sum, with no finite support restriction.

### 3.23 Normal states and maximal abelian subalgebras

In [NormalDiagonal.lean](SWStart/NormalDiagonal.lean), $R=C'$ denotes a concrete factor. For such an $R$ acting on a separable Hilbert space and possessing a separating unit vector, `NormalDiagonalStep` asks for a maximal abelian ∗-subalgebra $D\subset R$ and a unit vector $y\in H^{(\infty)}$ such that

$$
\langle y,(dT)^{(\infty)}y\rangle=\langle y,(Td)^{(\infty)}y\rangle
\quad(d\in D,\ T\in R).
$$

Here a vector in the countable direct sum represents a normal state. Suppose $E$ is a bimodule map into $D$ and the composite state $\omega_x\circ E$ has such a realization as a normal state. Then $E(dT)=dE(T)=E(T)d=E(Td)$. The theorem `diagonal_of_expectation` shows that these identities suffice for the required equality. The lemma uses only the stated properties of the given map. It neither establishes the existence of $E$ nor characterizes conditional expectations in general by these properties.

```lean
theorem no_trace_of_normal (h : NormalDiagonalStep.{u}) : NoTraceStep.{u}
theorem core_of_normal (h : NormalDiagonalStep.{u}) : SeparableCase.{u}
theorem main_of_normal (h : NormalDiagonalStep.{u}) : MainStatement.{u}
```

All three implications have been proved. They give a sufficient condition. The project proves neither `NormalDiagonalStep` nor its equivalence to the main theorem. In the $\mathrm{III}_1$ case, lines 1708–1727 of the manuscript invoke [the work of Houdayer and Marrakchi on the bicentralizer](https://arxiv.org/abs/2609.11462v2), together with theorems of Haagerup and Popa, to obtain a maximal abelian subalgebra admitting a conditional expectation. We mention this argument here to explain the approach taken in the manuscript. For the concrete representations required in the proof of the main theorem, the following sections give a different argument using finite families of projections and pairs of unitaries.

### 3.24 From finite families of projections to a maximal abelian subalgebra

In [LocalCuts.lean](SWStart/LocalCuts.lean), write $R=C'$ and $\phi_x(T)=\langle x,Tx\rangle$. We say that $p$ centralizes $\phi_x$ if $\phi_x(pa)=\phi_x(ap)$ for every $a\in R$. A stage consists of a unit vector $x$, a finite family $F$ of pairwise commuting projections, and a positive radius $r$, with every $p\in F$ centralizing $\phi_x$. A refinement retains all existing projections and places the new ball inside the old one.

For each $y$ in a fixed dense sequence of vectors and each tolerance $s=1/(k+1)$, test whether some $T\in R$ satisfies $\|T\|\le1$, commutes with $F$, and has $\|Tx-y\|<s$. Refine the stage so that either such a $T$ exists at every subsequent refinement or no such $T$ exists at the current stage and the radius is at most $s/4$. Carry out these countably many tests in succession. At each step require that the distance between the old and new centers plus the new radius be at most half the old radius. The vectors at the successive stages converge to a unit vector $z$, and all the selected projections centralize $\phi_z$.

The condition $\mathrm{LocalCutProperty}$ asserts the following. If a projection $d$ fails to centralize $\phi_z$, there is an $\varepsilon>0$ with the following property. For every finite family $F$ satisfying the preceding conditions and commuting with $d$, one can perturb $z$ by an arbitrarily small amount to a unit vector $v$ and adjoin a projection $p$ so that the enlarged family satisfies the same conditions for the perturbed vector and $\|[d,p]v\|\ge\varepsilon$. Crucially, $\varepsilon$ is independent of $F$.

Under this condition, every projection $d\in R$ that commutes with all the selected projections must centralize $\phi_z$. Otherwise choose $s<\varepsilon/8$ and take $y$ within $s/2$ of $dz$. The corresponding test cannot have failed, since in that case the center of the ball at that stage would be close enough to $z$ for $d$ itself to pass the test. After the local perturbation above, a test operator $T$ therefore still exists, with $\|Tv-dv\|<3s$. Since $p$ centralizes $\phi_v$, we have $\|(d-T)pv\|\le\|(d-T)v\|$. Using $Tp=pT$ now gives $\|[d,p]v\|\le2\|(d-T)v\|<6s$, a contradiction.

[CentralLimit.lean](SWStart/CentralLimit.lean) extends the resulting family to a maximal commuting family of projections. Approximation of self-adjoint operators by linear combinations of projections shows that the operators in $R$ commuting with this maximal family form a maximal abelian ∗-subalgebra, every element of which centralizes $\phi_z$.

### 3.25 From approximate to exact centralization

Put $E_p(a)=pap+(1-p)a(1-p)$. In a representation of sufficiently large multiplicity, the bound

$$
\left|\phi_x(a)-\phi_x(E_p(a))\right|<3r^2/4
\qquad (a\in R,\ \|a\|\le4),
$$

implies that there is a unit vector $v$ with $\|x-v\|<2r$ and $\phi_v=\phi_x\circ E_p$. In [PinchState.lean](SWStart/PinchState.lean), one first takes isometries $s,t$ in $R'$ with orthogonal ranges and sets $y=s p x+t(1-p)x$. This vector realizes the pinched state. Applying the error bound to $a=T^*T$ and then using the isometry matching argument of Section 3.16 moves $y$ into a neighborhood of $x$. Every projection that commutes with $p$ and centralizes $\phi_x$ still centralizes $\phi_v$, and $p$ itself centralizes $\phi_v$. Changing the vector decreases the norm of the commutator applied to it by at most $2\|x-v\|$.

[FinitePinching.lean](SWStart/FinitePinching.lean) applies these pinching maps successively along the finite family $F$. The resulting map $E$ preserves $\phi_x$, is contractive, and is a bimodule map over $R\cap F'$. For $d\in R\cap F'$, replacing $a$ by $E(a)$ leaves $\phi_x([d,a])$ unchanged. If a projection $p$ in $R\cap F'$ satisfies the preceding error bound there, the bimodule property of $E$ gives the same bound on $R$. This removes the explicit dependence on the finite family.

[UniformDetection.lean](SWStart/UniformDetection.lean) obtains the requisite multiplicity by taking a countable direct sum. Matrix units show that the amplified algebra equals its bicommutant. Taking the inverse image of a maximal abelian ∗-subalgebra in the amplification gives the normal state condition of Section 3.23.

### 3.26 Pairs of unitaries that almost fix a vector

For $R=S'$, let $G$ consist of all products $u v$ of unitaries $u\in R$ and $v\in R'$. Given a unit vector $x$, we say that $z$ satisfies the stability condition if

$$
\forall\varepsilon>0\ \exists\delta>0\ \forall w\in G,\quad
\|wx-x\|<\delta\ \Longrightarrow\ \|wz-z\|<\varepsilon .
$$

**Vector symmetry.** The assertion $\mathrm{PairSymmetry}$ requires the following implication in every separable representation. If $z$ satisfies the stability condition and can be approximated arbitrarily closely by vectors $a x$ with $a\in R$ a self-adjoint contraction, then

$$
\langle z,T x\rangle=\langle x,T z\rangle\quad(T\in R).
$$

In [SupportedTrace.lean](SWStart/SupportedTrace.lean), `realImage_exact` uses a weak operator limit to strengthen the approximation to the equality $z=a x$. The symmetry identity above is equivalent to the assertion that $a$ centralizes $\phi_x$. Sections 3.30–3.41 derive this identity from stability.

[NearMeans.lean](SWStart/NearMeans.lean) starts with the vector $d x$ for a projection $d\in R$. For each $t>0$, form finite iterated midpoints of vectors $w d x$ with $\|wx-x\|<t$. As $t$ tends to zero, choose a sequence whose norms approach the respective infima. The parallelogram identity shows that this sequence is Cauchy. If $g$ almost fixes $x$, left multiplication of the entire average by $g$ increases the allowed error only slightly. Minimality then gives stability of the limit vector $z$. The identity $w d x = (u d u^*) w x$ shows that $z$ also satisfies the approximation condition involving self-adjoint contractions.

Assuming $\mathrm{PairSymmetry}$, the symmetry identity gives, for every $a\in R$,

$$
|\phi_x([d,a])|\le 2\|a\|\|z-dx\|.
$$

Thus if the left-hand side is at least $c>0$ and $\|a\|\le L$, there is a $w$ that moves $x$ by an arbitrarily small amount while moving $dx$ by at least a fixed positive distance. This lower bound depends only on $c,L$.

### 3.27 From pairs of unitaries to a single projection

[PairSlices.lean](SWStart/PairSlices.lean) first decomposes the pair of unitaries into real and imaginary parts. For at least one pair of self-adjoint contractions $X\in R$, $Y\in R'$, the distance between their values at $dx$ retains at least half the original lower bound, while their values at $x$ can still be made arbitrarily close. For thresholds $0\le s<t\le1/8$, take the upper spectral projections $p,q$ of $X,Y$, respectively. Comparing quadratic forms on the range of $(1-p)q$ gives

$$
(t-s)\|(1-p)q x\|\le\|(X-Y)x\| .
$$

[CutSeparation.lean](SWStart/CutSeparation.lean) uses the identity

$$
\|(p-q)x\|^2=\|px\|^2-\|qx\|^2+2\|(1-p)q x\|^2.
$$

If the projections at two consecutive thresholds differ by at least $\delta$ on $x$ and the last term on the right is less than $\delta^2/2$, the squared norm of the projected vector decreases by at least $\delta^2/2$. Alternating between $X$ and $Y$ for more than $2/\delta^2$ steps would give a contradiction. We can therefore find a pair of projections whose values at $x$ are arbitrarily close.

At the same time, the displacement at $dx$ must remain large. Suppose every pair of projections sufficiently close on $x$ differs by at most $\varepsilon$ on $dx$. Replace $X$ by $\frac43(X-p+\frac12)$ and make the corresponding replacement for $Y$. Both operators remain self-adjoint contractions. If the original lower bound on the displacement at $dx$ is $k\ge8\varepsilon$, the replacement increases it by at least $\varepsilon$. Iteration would eventually give a bound greater than $2\|dx\|$, a contradiction.

In [PairDetection.lean](SWStart/PairDetection.lean), the fact that $q\in R'$ gives $\|[d,p]x\|\ge\|(p-q)dx\|-\|(p-q)x\|$. The identity $a-E_p(a)=[p,[p,a]]$ bounds the pinching error by $16\|(p-q)x\|$ whenever $\|a\|\le4$. This supplies the projection needed in Section 3.25.

### 3.28 Excluding tracial corners

Under `FactorInputs`, the theorem `exclude_commutant_trace_corner` in [SupportedTrace.lean](SWStart/SupportedTrace.lean) directly rules out a projection $p$ in the commutant $R$ of the countable amplification of the restricted representation and a unit vector $z$ such that $p z=z$ and $\phi_z$ is tracial on $pRp$. The proof starts with the singleton family $\{p\}$. For any projection commuting with $p$, centralization can be checked by compression to this corner. We can thus extend the family to a maximal commuting family of projections and apply Section 3.20. The earlier theorem `exclude_trace_corner` concerns a different algebra, the bicommutant. Neither result asserts that every factor admits such a corner.

### 3.29 From finite projections to tracial corners

Let $N=\sigma(B)'$. In [MvNBasic.lean](SWStart/MvNBasic.lean), a projection $e$ is finite if no proper subprojection is Murray–von Neumann equivalent to it. This definition involves only projections and partial isometries. The existence of a vector inducing a trace on the corner requires a separate proof.

The sequence of modules from [MvNCompare.lean](SWStart/MvNCompare.lean) through [MvNTrace.lean](SWStart/MvNTrace.lean) shows that, for a separable factor representation, a nonzero finite projection in $N$ gives a unit vector in the countable amplification. This vector satisfies the trace condition on the right, and traciality can also be tested on the corner determined by the amplification of the original projection. See `mvn_finite_right_trace` and `mvn_tracial_corner`. Section 3.28 thus rules out nonzero finite projections.

[MvNInfinite.lean](SWStart/MvNInfinite.lean) turns to the existence of isometries. For every nonzero projection $p$, we can choose $u_i$ such that

$$
u_i^*u_i=1,\qquad p u_i=u_i,\qquad u_i^*u_j=0\quad(i\ne j).
$$

[MvNRight.lean](SWStart/MvNRight.lean) treats the other side. If Proposition 4.2 gives rise to a counterexample satisfying `FactorInputs`, this condition holds in both $N$ and $N'$. The problem left by `mvn_no_trace_of_infinite` is to construct a normal state and a maximal abelian subalgebra for such a factor.

### 3.30 Compression to the supports and estimates for finite columns

[StandardPair.lean](SWStart/StandardPair.lean) compresses the pairs of unitaries to the cyclic subspaces on the two sides. For $R=S'$ and a unit vector $x$, it suffices to prove vector symmetry when both $Rx$ and $R'x$ are dense. By `realImage_exact`, the vector under consideration can be written exactly as $a x$ for a self-adjoint contraction $a\in R$.

[Rademacher.lean](SWStart/Rademacher.lean) and [PairedColumns.lean](SWStart/PairedColumns.lean) extend the stability property to finite columns. Take $a_i\in R$ and $b_i\in R'$. For each family require that both the row and the column sums of squares have norm at most $C$. Put

$$
E(y)=\sum_i\|(a_i-b_i)y\|^2+\sum_i\|(a_i^*-b_i^*)y\|^2.
$$

For a stable vector $z$ and every $\varepsilon>0$, there exists $\delta>0$ such that $E(x)\le\delta$ implies $E(z)<\varepsilon$. The same $\delta$ works for every finite index set. The order of these quantifiers is explicit in the signature of `StableVec.paired_columns`.

### 3.31 Bounded modular operators and real orthogonal projections

In what follows, let $R=S'$ and let $x$ be a cyclic and separating unit vector. On the underlying real Hilbert space, let $P$ be the orthogonal projection onto $\overline{R_{\mathrm{sa}}x}$ and put $Q=-iPi$. Define

$$
D=P+Q-1,\qquad L=P-Q,\qquad F=(1-D^2)^{1/2}.
$$

[RealPlanes.lean](SWStart/RealPlanes.lean) and [PolarPlane.lean](SWStart/PolarPlane.lean) show that $D$ is complex linear, $L$ is conjugate linear, $L^2=1-D^2$, and $DL=-LD$. Density of the two orbits implies that $F$ is injective and has dense range. Define $J(Fy)=Ly$ on this range and extend by continuity. The result is an antiunitary involution $J$ satisfying $Jx=x$ and $JD=-DJ$. Here $D$ is a bounded self-adjoint contraction.

The theorem `solve_planeEquation` in [PlaneExchange.lean](SWStart/PlaneExchange.lean) takes a self-adjoint contraction $b\in R'$. For each real $t$, it produces a self-adjoint contraction $a\in R$ satisfying

$$
a-DaD+it(Da-aD)=LbL=F(JbJ)F.
$$

This step follows the approach of [Rieffel and Van Daele’s bounded-operator proof](https://msp.org/pjm/1977/69-1/pjm-v69-n1-p17-s.pdf). The formalization verifies separately the compression on the real Hilbert space, the inner product identities, and the solution of the equation.

### 3.32 Recovering modular conjugation from the equation

[Pencil.lean](SWStart/Pencil.lean) replaces $it$ by a complex parameter in the open unit disk and constructs a power series solution. Estimates for sums of squares at successive orders bound the coefficients. Strong convergence of $D^n$ gives uniqueness of the solution. Taking matrix coefficients of the commutators extends the commutation relations from purely imaginary to real parameter values.

[ModCalc.lean](SWStart/ModCalc.lean), [Wave.lean](SWStart/Wave.lean), [Symbol.lean](SWStart/Symbol.lean), and [Conjugate.lean](SWStart/Conjugate.lean) handle the continuous functional calculus and the endpoints. Write $U_s$ for the unitary corresponding to $\exp(is\operatorname{atanh}D)$. Since $\operatorname{atanh}$ diverges at both endpoints, the construction first works on a dense set of spectrally localized vectors and then extends by boundedness. The theorem `azConjugate` deduces $U_s(JbJ)U_s^*\in R$ from the equation above.

Setting $s=0$ gives $JR'J\subseteq R$. The result `PlaneData.mirror_mem` supplies the inclusion needed in the other direction. Thus `standard_modular` constructs `StandardModular` from the density of the two orbits alone. The proof of the main theorem therefore does not take Tomita’s theorem as a hypothesis.

### 3.33 A criterion for membership in the center of the stable algebra

Let $K$ be the closed subspace of stable vectors and $p$ the orthogonal projection onto $K$. For this part of the proof put $B=R\cap\{p\}'$, the algebra `stableAlgebra` of [StableAlgebra.lean](SWStart/StableAlgebra.lean). For $a\in R$ we have

$$
a\in B\quad\Longleftrightarrow\quad a x\in K\text{ and }a^*x\in K.
$$

The theorem `stable_expectation` gives a single $b\in B$ satisfying both $p a x=b x$ and $p a^*x=b^*x$. For self-adjoint $a\in B$, `StandardModular.center_sa_iff` in [StableCentre.lean](SWStart/StableCentre.lean) further gives

$$
D(a x)=0\quad\Longleftrightarrow\quad \forall b\in B,\ ab=ba.
$$

It therefore suffices to prove that the stable algebra is abelian. We continue to denote the stable algebra by $B$ until the final section, where we return to Proposition 4.2 and Theorem 1.2.

### 3.34 Obtaining arbitrary modular frequencies in a nonabelian central corner

Suppose $B$ is nonabelian. [FreqCorner.lean](SWStart/FreqCorner.lean) constructs a nonzero central projection $e$ such that $z B$ is nonabelian for every nonzero central subprojection $z\leq e$. This is the precise meaning of `FreqNonabelian`. Write

$$
\sigma_t(a)=U_t a U_t^*,\qquad
D=\tanh\theta,\qquad U_t=\exp(it\theta).
$$

Here $\theta$ serves only to describe the frequency coordinate. The Lean implementation uses the continuous functional calculus of the bounded operator $D$. A vector $y$ has frequency band $I$ if every continuous spectral test function that vanishes on $I$ annihilates $y$. See `AzBand`. The corresponding operator filter is $\int k(t)\sigma_t(a)\,dt$, defined by its action on each vector.

[BandProduct.lean](SWStart/BandProduct.lean) shows that under multiplication the centers of the frequency bands add, as do their half-widths. [FreqSpectrum.lean](SWStart/FreqSpectrum.lean) proves `FreqNonabelian.available`. The key observation is that a spectral gap around zero forces all elements in a sufficiently narrow band about zero to be central. Passing to central corners and taking products and adjoints allows one to test this rigidity on narrow bands. In a central corner with no abelian direct summand, nonzero frequencies occur arbitrarily close to zero. Taking products and narrowing the bands then gives every real frequency.

### 3.35 Normalization and the second flow

Let $J$ be the modular conjugation and put $r=\exp s$. The error in the approximate frequency relation is measured by the vector difference

$$
\operatorname{radFreq}(T)=Tx-rJ(T^*x)
$$

On the corner above, [FreqSeeds.lean](SWStart/FreqSeeds.lean) and [Normalization.lean](SWStart/Normalization.lean) give uniformly bounded sequences $T_n$ satisfying $eT_n=T_n$ and $\operatorname{radFreq}(T_n)\to0$, with the following limits in the weak operator topology.

$$
T_n^*T_n\longrightarrow e,\qquad T_nT_n^*\longrightarrow r^{-2}e.
$$

In [FrequencyLink.lean](SWStart/FrequencyLink.lean), `FreqLink` requires a uniform frequency tolerance for each prescribed norm bound and error. Whenever $T\in B$ satisfies the norm bound, $eT=T$, and the frequency error is below the tolerance, $\|(aT-Tb)x\|$ must be smaller than the prescribed error. The resulting $b$ is unique on $e$. Set $b=a$ on $1-e$ and write $b=\beta_s(a)$. One purpose of the normalized sequences is to ensure this uniqueness.

[BetaAction.lean](SWStart/BetaAction.lean), [BetaIsometry.lean](SWStart/BetaIsometry.lean), and [BetaContinuity.lean](SWStart/BetaContinuity.lean) give a strongly continuous action preserving multiplication, adjoints, and norms. [BetaModular.lean](SWStart/BetaModular.lean) shows that $\beta$ commutes with $\sigma$. Both actions fix the center pointwise and preserve the norm of the vector obtained by applying an operator to $x$.

### 3.36 Joint localization in two frequency bands

For a strongly continuous, uniformly bounded family of operators $A(t)$, [BetaTest.lean](SWStart/BetaTest.lean) defines the second kind of frequency band using integrable vector-valued functions $w$. If

$$
\int e^{ist}w(t)\,dt=0\quad(s\in[p-q,p+q])
\qquad\Longrightarrow\qquad
\int A(t)w(t)\,dt=0,
$$

for every such function, we say that $A$ satisfies the test for this interval. For $\beta_t(a)$ and $\beta_t(a^*)$, use the tests centered at $p$ and $-p$, respectively. For a product it suffices to apply the two tests in succession. If the Fourier transform of $w$ vanishes on the sum of the two bands, apply the second test to $e^{ist} w(t)$ for each $s$ in the first band.

[BetaFourier.lean](SWStart/BetaFourier.lean) uses Fejér inversion to treat vector-valued tests whose Fourier transforms vanish at every frequency. [BetaConv.lean](SWStart/BetaConv.lean) relates filtering to convolution. [BetaFix.lean](SWStart/BetaFix.lean) shows that a filter whose transform is identically one on a given band fixes every element in that band. [BetaCover.lean](SWStart/BetaCover.lean) uses finite covers of compact sets to pass from local vanishing to global vanishing.

This gives `BetaSource.second` in [BetaSecond.lean](SWStart/BetaSecond.lean). A point $(r,p)$ is a joint frequency if, for every half-width $q>0$, there is a nonzero $a\in eB$ such that the modular frequency band of $a x$ lies in $[r-q,r+q]$ and the second frequency band of $a$ lies in $[p-q,p+q]$. The choice of $a$ may depend on $q$. We shall show that every such point satisfies

$$
rp\in\pi\mathbb Z.
$$

### 3.37 Translation and sampling at individual frequencies

Fix $0<q\leq1$ and an element $a$ as above. Translate it by time $g$ under the modular flow, then filter it with a time kernel $k$ to obtain an operator $Y_s$ with a frequency window centered at $s$ and of half-width $0<\delta\leq q$. By `StandardModular.packet_zero` in [BetaPacket.lean](SWStart/BetaPacket.lean),

$$
|s-r|>q+\delta\quad\Longrightarrow\quad Y_s=0.
$$

Thus all contributing frequencies $s$ satisfy $|s|\leq M=|r|+2$. Localization also ensures that the second frequency band of $Y_s$ remains in $[p-q,p+q]$.

The technical difficulty is that for a finite set of sample points $s_i$, we must apply a different $\beta_{s_i}$ to each $Y_{s_i}$. For fixed $v$, the map $\beta_v$ preserves sums of positive operators and their norms, hence also the weighted column bound. To allow $v$ to vary with $i$, take a flat-top window equal to one on the second frequency band and denote its time kernel by $l$. Translation then has the integral representation

$$
\beta_s(T)y=\int l(v-s)\beta_v(T)y\,dv.
$$

[PulseEnvelope.lean](SWStart/PulseEnvelope.lean) gives a single integrable majorant for the translated kernels for all $|s|\leq M$. Applying the weighted Cauchy–Schwarz inequality in [PulseColumn.lean](SWStart/PulseColumn.lean) to $T=Y_{s_i}^*$ with the corresponding square-root weights gives the required row bound. On the support, the exponential weights $\exp(2s_i)$ are at most $\exp(2M)$.

Once $a$ is fixed, finite sampling in [PacketSample.lean](SWStart/PacketSample.lean) and `StandardModular.rad_packet` give the following estimate. Let $F_b$ be the nonnegative Fejér weight and put $V=\int |k(u)|^2du>0$. For every $\varepsilon>0$ we can choose $\delta$ sufficiently small that, for every translation $g$ and every $b>0$,

$$
\int F_b(s)\|(Y_s a-\beta_{-s}(a)Y_s)x\|^2ds\leq\varepsilon V.
$$

The order of the choices matters here. Fixing $q$ and $a$ before choosing $\delta$ allows the sampling constants to depend on $a$.

### 3.38 Removing the Fejér weight and controlling the error

Fix $\alpha>0$. Before choosing a nonzero $a$, reduce the half-width $q$ of the joint frequency bands until $\lambda=\exp(-ipr)$ satisfies $|e^{-ips}-\lambda|\leq\alpha$ whenever $|s-r|\leq 2q$. The estimate for differences of the flat-top window kernels also allows us to choose a nonnegative integrable function $W$ with $\int W\leq\alpha$ such that

$$
|l(v+s)-e^{-ips}l(v)|\leq W(v)
\qquad (|s|\leq M).
$$

This follows from scaling the time kernel, continuity under translation, and dominated convergence. Applying the weighted Cauchy–Schwarz inequality to $Y_s x$ gives

$$
\big\|(\beta_{-s}(a)-e^{-ips}a)Y_s x\big\|^2
\leq \alpha\int W(v)\|\beta_v(a)Y_s x\|^2dv.
$$

Write $K(t)=|k(t)|^2$. Then $K$ is nonnegative and even, with integral $V$. Also put

$$
P(u)=\|\sigma_u(a)a x-\lambda a\sigma_u(a)x\|^2,\quad
Q(u,v)=\|\beta_v(a)\sigma_u(a)x\|^2.
$$

Split the error into the commutation error for the frequency packet, the translation error for the flat-top window, and the scalar phase error, with coefficients $2,4,4$, respectively. [PulseIntegral.lean](SWStart/PulseIntegral.lean) gives the double integral estimate for the kernel difference. [BetaEnergy.lean](SWStart/BetaEnergy.lean) applies `azEnergyBound` from [FejerEnergy.lean](SWStart/FejerEnergy.lean) to the two product terms on the right. On the left, use `azEnergyLimit` to let $b\downarrow0$. For every $g$ this gives

$$
\begin{aligned}
\int K(t)P(t+g)dt
  &\leq 2\varepsilon V \\
  &\quad+4\alpha\int W(v)\left(\int K(t)Q(t+g,v)dt\right)dv\\
  &\quad+4\alpha^2\int K(t)Q(t+g,0)dt .
\end{aligned}
$$

The theorem `BetaSource.packet_estimate` in [BetaBound.lean](SWStart/BetaBound.lean) retains the product terms so that the next step can compare both sides with the same central quantity.

### 3.39 Eliminating the central mass by symmetric averaging

Let $z$ be the central average of $a^*a$, so that $zx$ is the orthogonal projection of $a^*a x$ onto the subspace of vectors invariant under all $U_t$. See [CentralAverage.lean](SWStart/CentralAverage.lean). Put $C=\|zx\|^2$. Since $x$ is itself invariant, $\langle x,zx\rangle=\|a x\|^2$. The operator is nonzero and the vector is separating, so $C>0$.

Approximate $zx$ by a convex combination of finitely many modular translates, then take the difference of two independent translations with this law. This gives a symmetric finite distribution $(g_i,w_i)$. The uniform operator norm bound and the density of $R'x$ allow us to pass from approximation at $x$ to approximation at the fixed vector $a x$. Since both flows fix central elements and commute with one another, we can choose the same translation law to satisfy both estimates

$$
\frac C2\leq\sum_i w_i\|\sigma_{t+g_i}(a)a x\|^2\leq\frac{3C}2,
\qquad
\frac C2\leq\sum_i w_i Q(t+g_i,v)\leq\frac{3C}2
$$

for all $t,v$. See `BetaSource.freq_symmetric` for the precise statement.

For $|\lambda|=1$ and vectors $y,b$, the identity
$(1-\lambda^2)y=(y-\lambda b)+\lambda(b-\lambda y)$
reduces the phase difference to the two errors obtained by multiplying in opposite orders. Symmetry of the translation law and evenness of $K$ give the same integral bound for both orders. Thus

$$
|1-\lambda^2|^2\, V\,C/2
\leq 4(2\varepsilon V+12\alpha^2 V C).
$$

First cancel $V>0$, then let $\varepsilon$ tend to zero with $a$ and $C>0$ fixed. This gives $|1-\lambda^2|^2\leq96\alpha^2$. Finally let $\alpha$ tend to zero to obtain $\lambda^2=1$, or equivalently $rp\in\pi\mathbb Z$. This order of limits requires no uniform lower bound on the central mass of the elements $a$ chosen at different bandwidths. See `BetaSource.phase` in [BetaConclusion.lean](SWStart/BetaConclusion.lean).

### 3.40 From the phase condition to commutativity of the stable algebra

[FreqJointGeometry.lean](SWStart/FreqJointGeometry.lean) and [FreqMixed.lean](SWStart/FreqMixed.lean) address the geometric constraints on joint frequencies. If both coordinates of a joint frequency are nonzero, the product $rp$ can take only one lattice value among joint frequencies in a sufficiently small neighborhood. After passing to a nonzero central subprojection, we use additivity of frequency bands and small frequencies on a coordinate axis to construct two joint frequencies whose values in one coordinate are arbitrarily close while their values in the other are separated by a strictly positive amount. The geometric lemma rules this out. Thus every element whose second frequency band avoids zero is central. This is `FreqSecond.center`.

The action $\beta$ fixes the center pointwise. Consequently, the output of a $\beta$-filter supported away from zero is fixed and must vanish. In [BetaPhase.lean](SWStart/BetaPhase.lean), `filter_eq_of_off` further shows that two filter kernels whose transforms agree near zero give the same operator on $eB$. Letting the width of a window centered at zero tend to infinity recovers the original operator. Letting the width tend to zero and using the estimate for translation differences then gives $\beta_s(a)=a$. The definition on $1-e$ extends the identity to all of $B$. The theorem `BetaSource.fixed_of_phase` in [BetaIdentity.lean](SWStart/BetaIdentity.lean) combines these steps.

[MixProjection.lean](SWStart/MixProjection.lean) and [Expectation.lean](SWStart/Expectation.lean) prove that the expectation onto the stable algebra defined by $E(T)x=pTx$ can be approximated on any finite set of vectors by finite convex averages, and that $\|E(T)\|\leq\|T\|$. Here $p$ is the projection onto the stable subspace from Section 3.33. Using the lower bound for a nonzero commutator in [PacketLower.lean](SWStart/PacketLower.lean), `rad_packet_commute` in [PacketFinish.lean](SWStart/PacketFinish.lean) shows that every $a\in eB$ commutes with every $b\in B$. This contradicts the choice of the nonzero corner. Hence $B$ is abelian.

### 3.41 Returning to the three conclusions of the manuscript

[Results.lean](SWStart/Results.lean) deduces `no_trace_step` from `stable_abelian` and `no_trace_of_stable_abelian`. This argument assumes neither the existence of a tracial vector nor flatness of extensions, and it requires no additional structural hypothesis on factors. Next `core_after_large` gives `proposition_4_2`. Applying `main_of_core` and `local_of_core` then yields `theorem_1_2` and `corollary_1_3`, respectively. For the original definitions of the statements, examples of how to unfold and use them, and the commands for checking their axioms, see [SWStart.lean](SWStart.lean).

[Back to the roadmap](README.md)
