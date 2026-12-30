# PureSW · The pure-state Stone–Weierstrass problem

A Lean 4 formalization of Theorem 1.2, Proposition 4.2, and Corollary 1.3 of **Teng Zhang, [*On the Stone–Weierstrass problem*](https://hexagonmath.org/2611.01252v1)**, Hexagon 2611.01252v1, November 28, 2026.

[Main proofs](SWStart/Results.lean) · [Definitions](SWStart/Basic.lean) · [Proof guide](ProofGuide.md) · [Axiom audit](Audit.txt) · [Single Lean file](PureSW_All.lean)

## Main result

Let $B$ be a closed $C^*$-subalgebra of a possibly nonunital $C^*$-algebra $A$. Suppose that no two distinct functionals in $P(A) \cup \{0\}$ agree on $B$, where $P(A)$ is the set of pure states of $A$. **If either $B$ or the Banach space $A/B$ is separable, then $B=A$.**

The quotient uses the underlying closed linear subspace of $B$. There is no ideal assumption. The alternative in the separability hypothesis matters. The case where both $B$ and $A/B$ are nonseparable remains outside the scope of this theorem.

| Result | Lean declaration in `PureSW` | Statement |
|---|---|---|
| Theorem 1.2 | [`theorem_1_2`](SWStart/Results.lean#L28) | [`MainStatement`](SWStart/Basic.lean#L40) |
| Proposition 4.2 | [`proposition_4_2`](SWStart/Results.lean#L24) | [`SeparableCase`](SWStart/Basic.lean#L58) |
| Corollary 1.3 | [`corollary_1_3`](SWStart/Results.lean#L32) | [`LocalStatement`](SWStart/Basic.lean#L143) |
| The case without a trace vector | [`no_trace_step`](SWStart/Results.lean#L20) | [`NoTraceStep`](SWStart/AfterTrace.lean#L53) |
| Commutativity of the stable algebra | [`stable_abelian`](SWStart/Results.lean#L14) | [`StableAbelian`](SWStart/StableCentre.lean#L229) |

**Proposition 4.2** assumes a common identity, separability of $A$, and separation of $P(A)$ by $B$. It concludes that $B=A$.

**Corollary 1.3** assumes a common identity and separation of $P(A)$ by $B$. For a self-adjoint $a \in A$, it gives

$$
a \in B \quad\Longleftrightarrow\quad
\{au+B : u\in\mathcal U(B)\} \text{ is separable in } A/B.
$$

Here separability concerns the right unitary orbit of a single coset. Products are taken in $A$ before passing to the quotient.

## Build and verify

The project pins [Lean 4.35.0](lean-toolchain) and [mathlib at commit `56a005855e`](lakefile.toml). With Git and [elan](https://leanprover-community.github.io/get_started.html) installed, run the following from a terminal.

```sh
git clone https://github.com/zhangteng2000/PureSW.git
cd PureSW
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The first two Lake commands obtain dependencies and cached builds. Keep the generated `lake-manifest.json`. For subsequent checks, use the last two commands.

The [library entry point](SWStart.lean) expands the hypotheses of the three results and checks that the proofs have exactly the required types. For a short check in another file, use

```lean
import SWStart

open PureSW
universe u

example : NoTraceStep.{u} := no_trace_step
example : SeparableCase.{u} := proposition_4_2
example : MainStatement.{u} := theorem_1_2
example : LocalStatement.{u} := corollary_1_3

#print axioms PureSW.theorem_1_2
```

The expected axiom report is

```text
'PureSW.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Signatures.txt](Signatures.txt) records the types and expanded definitions. [Audit.lean](Audit.lean) checks the axiom dependencies of all 2,275 public theorems in the 272 proof modules. [Audit.txt](Audit.txt) contains the full output. The only axioms that occur are `propext`, `Classical.choice`, and `Quot.sound`. The proofs use no `sorry`, `admit`, or additional axioms.

### Single-file check and kernel replay

[PureSW_All.lean](PureSW_All.lean) combines the modules in dependency order and imports only mathlib. Once the dependencies are available, it can be checked independently with

```sh
lake env lean PureSW_All.lean
```

To replay the compiled declarations with Lean's `leanchecker`, run these commands in PowerShell from the project root.

```powershell
lake env lean -o PureSW_All.olean PureSW_All.lean
$env:LEAN_PATH = "$PWD;" + $env:LEAN_PATH
lake env leanchecker -v PureSW_All
```

The original verification used a local cache of the pinned dependencies. Each module compiled separately. Both the combined proof and its kernel replay completed successfully. The English edition changes only documentation and comments. A comparison with the checked sources verifies that all Lean code outside comments is unchanged. The compiler reports some unused bindings, tactic style warnings, and deprecated lemma names.

## How the proof works

The formalization follows the statements in [the paper](https://hexagonmath.org/2611.01252v1). It uses alternative arguments for the factor case without a trace vector and for the reflection lemma. The [proof guide](ProofGuide.md) distinguishes the arguments used in the final proof from earlier conditional reductions.

### From the case without a trace vector to Proposition 4.2

1. [StableCentre](SWStart/StableCentre.lean) reduces a symmetry property of stable vectors for pairs of unitaries to commutativity of the stable algebra. [Conjugate](SWStart/Conjugate.lean) supplies the bounded modular theory used in the standard representation.
2. [FreqCorner](SWStart/FreqCorner.lean) isolates a central corner with no nonzero abelian direct summand. [FreqSeeds](SWStart/FreqSeeds.lean) and [Normalization](SWStart/Normalization.lean) give the frequencies and normalized columns on this corner.
3. [BetaSource](SWStart/BetaSource.lean) constructs a second flow $\beta$ commuting with the modular flow $\sigma$. [BetaSecond](SWStart/BetaSecond.lean) controls both frequency bands. [BetaPhase](SWStart/BetaPhase.lean) reduces the problem to a phase condition on joint frequencies.
4. Sampling a nonzero element in a narrow band and averaging over symmetric time shifts gives $st\in\pi\mathbb Z$ for each joint frequency $(s,t)$. [FreqMixed](SWStart/FreqMixed.lean) then forces the nonzero frequency components of $\beta$ to vanish, so the action is trivial.
5. The lower bound in [PacketLower](SWStart/PacketLower.lean) and the averaging estimate in [Expectation](SWStart/Expectation.lean) force the chosen corner to vanish. [Results](SWStart/Results.lean) deduces `no_trace_step` from `stable_abelian` and combines the branches to obtain `proposition_4_2`.

### From Proposition 4.2 to Theorem 1.2

**Separable subalgebra.** In the common identity case, fix $a\in A$ and take $C=C^*(B,a)$. The algebra $C$ is separable. If two pure states on $C$ agree on $B$, extend each to a pure state on $A$. Separation on $A$ makes the extensions equal, hence the original states agree. Proposition 4.2 applied to $(C,B)$ gives $a\in B$. This uses [existence of pure extensions](SWStart/States.lean), which avoids any assumption that restriction preserves purity.

**Separable quotient.** [Reflection](SWStart/Reflection.lean) proves the two conclusions of Lemma 5.1 simultaneously. It constructs a separable $C$ for which the map $C/(C\cap B)\to A/B$ is a surjective isometry and $C\cap B$ separates $P(C)$. Proposition 4.2 now gives $C\subseteq B$, and surjectivity gives $A=B+C=B$. Section 2 of the [proof guide](ProofGuide.md) explains the simultaneous extension argument.

**Removing the common identity.** [Unitization](SWStart/Unitization.lean) adjoins an external identity to both algebras, including when one already has an identity. A pure state on $A^+$ restricts to a pure state or zero on $A$. This suffices to pass separation to $B^+$. The proof transfers the two separability alternatives separately, using a continuous surjection $A/B\to A^+/B^+$ for the quotient. Intersecting $B^+=A^+$ with $A$ finishes the proof.

### The orbit criterion in Corollary 1.3

When $a\in B$, the orbit in the quotient consists of zero. Conversely, taking adjoints transfers separability of the right orbit to the left orbit for self-adjoint $a$. Countable approximations on the two sides then control the two-sided orbit. The paper proceeds by induction on the number of occurrences of $a$ in a word. [Local](SWStart/Local.lean) uses `Small.product` for sets stable under multiplication by $B$ on both sides and iterates sums, products, adjoints, and closure. It follows that $C^*(B,a)/B$ is separable. Pure extension and Theorem 1.2 give $a\in B$.

<details>
<summary>Comparing the reflection argument with the manuscript</summary>

The construction in Lean retains the separable hull, quotient isometry, countable right actions, and final reduction. The simultaneous approximation argument replaces the steps involving the bidual, atomic summands, and Jordan decomposition. The line numbers below refer to the source manuscript, with its first line numbered 1.

| Lines | Step in the manuscript |
|---|---|
| 2611–2651 | Start with a separable seed and representatives of a countable dense subset of $A/B$. Adjoin successively better approximants from $B$ for dense subsets at each stage and take the closed star subalgebra generated at each step. The closure of the increasing union is separable. |
| 2652–2674 | Extend the distance identity by the Lipschitz property of distance. The resulting quotient isometry has closed and dense range, giving $A=B+C$. |
| 2447–2540 | Use the common atomic part to locate the supremum $e$ of the support projections of the absolute values of self-adjoint annihilators of $B$. The corner $eA^{**}$ has no nonzero minimal projections. |
| 2541–2610, 2675–2699 | Choose a countable pointwise dense family of right unitary actions on the quotient. The support argument gives weak-star density of $eC$ in $eA^{**}$. |
| 2700–2772 | Extend the difference of two pure states to a norm-preserving self-adjoint functional annihilating $B$. Uniqueness of the minimal Jordan decomposition identifies its positive part on $C$. |
| 2773–2811 | Purity and weak-star density force every positive functional dominated by this positive part to be proportional to it. The resulting normal pure state contradicts the absence of minimal projections. |
| 2837–2847 | Apply Proposition 4.2 to the intersection and use surjectivity. |

</details>

## Proof index

The names below belong to the `PureSW` namespace. Each link points to the corresponding declaration.

| Declaration | Module | Single file |
|---|---|---:|
| `MainStatement` | [Basic.lean, line 40](SWStart/Basic.lean#L40) | [70](PureSW_All.lean#L70) |
| `SeparableCase` | [Basic.lean, line 58](SWStart/Basic.lean#L58) | [88](PureSW_All.lean#L88) |
| `LocalStatement` | [Basic.lean, line 143](SWStart/Basic.lean#L143) | [173](PureSW_All.lean#L173) |
| `LargeFlatStep` | [TwoSteps.lean, line 63](SWStart/TwoSteps.lean#L63) | [10287](PureSW_All.lean#L10287) |
| `NoTraceStep` | [AfterTrace.lean, line 53](SWStart/AfterTrace.lean#L53) | [11643](PureSW_All.lean#L11643) |
| `StableAbelian` | [StableCentre.lean, line 229](SWStart/StableCentre.lean#L229) | [29879](PureSW_All.lean#L29879) |
| `StandardModular.full_beta` | [BetaSource.lean, line 41](SWStart/BetaSource.lean#L41) | [43047](PureSW_All.lean#L43047) |
| `BetaSource.second` | [BetaSecond.lean, line 117](SWStart/BetaSecond.lean#L117) | [48283](PureSW_All.lean#L48283) |
| `StandardModular.rad_packet_commute` | [PacketFinish.lean, line 176](SWStart/PacketFinish.lean#L176) | [46060](PureSW_All.lean#L46060) |
| `BetaSource.fixed_of_phase` | [BetaIdentity.lean, line 125](SWStart/BetaIdentity.lean#L125) | [50639](PureSW_All.lean#L50639) |
| `BetaSource.moving_spin` | [BetaPulse.lean, line 126](SWStart/BetaPulse.lean#L126) | [51131](PureSW_All.lean#L51131) |
| `BetaSource.packet_estimate` | [BetaBound.lean, line 19](SWStart/BetaBound.lean#L19) | [51256](PureSW_All.lean#L51256) |
| `BetaSource.phase_estimate` | [BetaBound.lean, line 59](SWStart/BetaBound.lean#L59) | [51296](PureSW_All.lean#L51296) |
| `BetaSource.freq_lattice` | [FreqQuantization.lean, line 100](SWStart/FreqQuantization.lean#L100) | [51549](PureSW_All.lean#L51549) |
| `BetaSource.phase` | [BetaConclusion.lean, line 21](SWStart/BetaConclusion.lean#L21) | [51588](PureSW_All.lean#L51588) |
| `BetaSource.eliminate` | [BetaConclusion.lean, line 32](SWStart/BetaConclusion.lean#L32) | [51599](PureSW_All.lean#L51599) |
| `stable_abelian` | [Results.lean, line 14](SWStart/Results.lean#L14) | [51621](PureSW_All.lean#L51621) |
| `no_trace_step` | [Results.lean, line 20](SWStart/Results.lean#L20) | [51627](PureSW_All.lean#L51627) |
| `proposition_4_2` | [Results.lean, line 24](SWStart/Results.lean#L24) | [51631](PureSW_All.lean#L51631) |
| `theorem_1_2` | [Results.lean, line 28](SWStart/Results.lean#L28) | [51635](PureSW_All.lean#L51635) |
| `corollary_1_3` | [Results.lean, line 32](SWStart/Results.lean#L32) | [51639](PureSW_All.lean#L51639) |

## Citation

Teng Zhang. [*On the Stone–Weierstrass problem*](https://hexagonmath.org/2611.01252v1). Hexagon, version 1, November 28, 2026.

```bibtex
@misc{Zhang2026StoneWeierstrass,
  author       = {Zhang, Teng},
  title        = {On the {Stone--Weierstrass} problem},
  year         = {2026},
  howpublished = {Hexagon preprint 2611.01252v1},
  url          = {https://hexagonmath.org/2611.01252v1}
}
```
