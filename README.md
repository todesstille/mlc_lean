# Shrinking satellite copies of the Mandelbrot set

Lean 4 proofs accompanying two preprints by **Dmitry Redkin**. This repository concerns local connectivity at parameters specified by satellite addresses. General MLC remains open in this project.

| Paper | Formal statement | Scope |
| --- | --- | --- |
| [I. Shrinking satellite copies of the Mandelbrot set with angles ±1/q and growing denominators](https://doi.org/10.5281/zenodo.25247529) | [`MlcLean.Paper1.main`](MlcLean/Paper1.lean) | Shrinking, a singleton intersection and local connectivity from the signed address alone |
| [II. A finite criterion for uniform shrinking of satellite copies of the Mandelbrot set at angles ±1/q](https://doi.org/10.5281/zenodo.25251537) | [`MlcLean.Paper2.estimates`](MlcLean/Paper2.lean) | Theorems A and B **assume** the two bounds in §2.4. [Proposition A.1](MlcLean/Paper2.lean) is independent of both. |

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git. Run these commands from the repository root. The [toolchain](lean-toolchain) selects Lean 4.36.0 and [Lake's manifest](lake-manifest.json) pins the dependency revisions.

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

The first command fetches the Mathlib cache and is optional. The first build needs network access for dependencies. Allow **tens of gigabytes** for dependencies and generated files. All project sources are here. No other local repository is required.

[Checks.lean](Checks.lean) checks 55 named results. It fails on an unresolved name or a dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. Explicit hypotheses remain visible in the theorem types. For a smaller build, replace `lake build` by a single module target and inspect just that module.

```sh
lake build MlcLean.Counterexamples.CheraghiShishikura
lake env lean --stdin <<'LEAN'
module
import MlcLean.Counterexamples.CheraghiShishikura
open MlcLean.Counterexamples.CheraghiShishikura
#print Valid
#print Violation
#check full_exterior_counterexample
#print axioms full_exterior_counterexample
LEAN
```

## Part I · From an address to a point

Let $q_j\ge 2$ tend to infinity and be eventually nondecreasing. At stage $j$ attach the satellite of internal angle $\varepsilon_j/q_j$, with each sign independent. The diameters of the **full** copies tend to zero. Their intersection consists of one parameter and the Mandelbrot set is locally connected there. All three conclusions persist after any fixed preliminary tuning.

```lean
module
import MlcLean.Paper1

#check MlcLean.Paper1.main
#check MlcLean.Paper1.linear_copies
#print axioms MlcLean.Paper1.example_one_third
```

* [`signedPlane`](LeanLibrary/ComplexDynamics/EscapePaths/Angles.lean) builds the tower from the address. Index zero denotes the first attachment. The example starts with $1/3,1/4,1/5,\ldots$ and has no hypotheses.
* [`tower_locus`](LeanLibrary/ComplexDynamics/Tuning/WholeShift.lean) identifies each level with the full tuned locus. [`ConnectedAtPoint`](LeanLibrary/ComplexDynamics/CompactSides/Defs.lean) asks for a basis of connected neighborhoods in the relative topology.
* [`finiteCriterion`](MlcLean/Paper1.lean) gives the finite estimate at a prescribed cut. [`first_paper`](LeanLibrary/ComplexDynamics/EscapePaths/Result.lean) also gives the running-maximum criterion and the criterion with tests at arbitrarily large depths.
* The formal proof of the fixed-height bound uses [paths of escaping points](LeanLibrary/ComplexDynamics/EscapePaths/BothCrossings.lean). [`fixed_size` and `fixed_start`](LeanLibrary/ComplexDynamics/EscapePaths/Result.lean) allow constants depending on the depth. This replaces the appeal to Kapiamba for this step. The general estimate for arbitrary continued-fraction digits is outside this result.

## Part II · What is assumed

Under [`LossBounds`](LeanLibrary/ComplexDynamics/UniformCopyRate/Inputs.lean), Theorem A gives the uniform bound

$$
\mathrm{diam}(X_n) \le C \exp(-c \sqrt{\log P_n}), \qquad P_n = \prod_{j=1}^{n} q_j.
$$

The constants are independent of the word and its length. The denominators may drop arbitrarily far as long as they remain above the common threshold.

| Hypothesis in §2.4 | Lean definition | Sufficient condition proved in Lean |
| --- | --- | --- |
| (A) Single-level loss bounded by a constant times $(q_b+q_{b+1})^{3/4}$ in the near range | [`Near`](LeanLibrary/ComplexDynamics/LevelDebits/Hypotheses.lean) | [§5. Dirichlet energy bound implies (A)](LeanLibrary/ComplexDynamics/DirichletLoss/Result.lean) |
| (B) Signed loss on a distant interval bounded by $K(1+\log(q_b+q_{b+1}))$ independently of interval length | [`Far`](LeanLibrary/ComplexDynamics/LevelDebits/Hypotheses.lean) | [§6. Common deformation implies (B)](LeanLibrary/ComplexDynamics/TerminalGuarantees/Result.lean) |

Both conditions are explicit arguments. The repository does not establish the required uniform extension budgets or deformations for all high words. The Lean word ending at index `n` has length `n+1`. The paper's closed interval of levels $[m,h]$ becomes the half-open interval $[m,h+1)$.

| Result | Where to start |
| --- | --- |
| Theorem A and the eventual-threshold corollary | [`UniformCopyRate.theorem_A`, `local_tail`](LeanLibrary/ComplexDynamics/UniformCopyRate/Result.lean) |
| Theorem B and the limit of the logarithmic diameter ratio | [`RelativeAccuracy.theorem_B`](LeanLibrary/ComplexDynamics/RelativeAccuracy/Result.lean), [`CopyDiameterLimit.limit`](LeanLibrary/ComplexDynamics/CopyDiameterLimit/Result.lean) |
| Appendix A.1, a sufficiently large final jump | [`MlcLean.Paper2.lastJump`](MlcLean/Paper2.lean), with the jump constant chosen before the tail length |
| Appendix A.2, removal of the final logarithm and the bounded-drop limit | [`Improved`](LeanLibrary/ComplexDynamics/LastJumpAccuracy/Improved.lean), [`MlcLean.Paper2.boundedDropLimit`](MlcLean/Paper2.lean) |

The [general version](LeanLibrary/ComplexDynamics/EscapePaths/Result.lean) retains the range $0\le\alpha<\rho<1$. The [paper entry point](MlcLean/Paper2.lean) specializes to $\alpha=3/4$, $\rho=7/8$. The individual growth examples in §4 have no separate formal statements in this release.

## Reusing the mathematics

Import a module from the table to use its named exports. The underlying proofs keep their `LeanLibrary` namespaces. The files under [MlcLean](MlcLean) are short entry points, and [LeanLibrary/ComplexDynamics](LeanLibrary/ComplexDynamics) contains their dependencies.

| Import | Selected results |
| --- | --- |
| [`MlcLean.Literature.Milnor`](MlcLean/Literature/Milnor.lean) | Component uniformization, satellite chains, four-ray return, simplicity and marked-root tuning (§§7–8) |
| [`MlcLean.Literature.Straightening`](MlcLean/Literature/Straightening.lean) | Quadratic straightening, agreement of phase normalizations and composition on full loci |
| [`MlcLean.Literature.Schleicher`](MlcLean/Literature/Schleicher.lean) | Rational and periodic fibers, connected neighborhoods and shrinking nested copies |
| [`MlcLean.Literature.CheraghiShishikura`](MlcLean/Literature/CheraghiShishikura.lean) | The normalized class, derivative disk and logarithmic lift estimates related to Lemmas 3.10 and 3.12 |
| [`MlcLean.Counterexamples.CheraghiShishikura`](MlcLean/Counterexamples/CheraghiShishikura.lean) | The common-coordinate comparison and a separate estimate for projected coordinates |

### Scope of the counterexample

For the question about [Cheraghi–Shishikura, Lemma 3.13](https://arxiv.org/abs/1509.07843), compare the exact [domain and inequalities](LeanLibrary/ComplexDynamics/FixedCoordinateComparison/Defs.lean) with the source. [`full_exterior_counterexample`](LeanLibrary/ComplexDynamics/FixedCoordinateComparison/Result.lean) disproves both fixed-coordinate estimates on the full common exterior for the quadratic base. [`projected_comparison`](LeanLibrary/ComplexDynamics/ProjectedComparison/Result.lean) controls increments using an extra term for the distance between projections. This makes no claim about the validity of Theorem D.

## Provenance and license

Dmitry Redkin used AI systems extensively in the research, proof development and Lean formalization. Some arguments differ from the published preprints. Independent review of the definitions and correspondence with the papers is welcome. Each Lean theorem should be read with its own hypotheses.

* Original contributions are released under the [MIT License](LICENSE), copyright © 2026 Dmitry Redkin. Please retain the copyright and permission notice in copies or substantial portions.
* [PaperLib](PaperLib) contains selected files from [Google DeepMind's formal-papers](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib). These files and the adaptations [PetalChart.lean](LeanLibrary/ComplexDynamics/QuadraticContact/PetalChart.lean) and [Germ.lean](LeanLibrary/ComplexDynamics/HornAttraction/Germ.lean) retain [Apache-2.0](PaperLib/LICENSE). The source comments record the adaptations.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) are fetched by Lake. Their sources and build products are excluded from this repository.
