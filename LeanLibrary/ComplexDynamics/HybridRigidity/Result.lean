module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Degree
public import LeanLibrary.ComplexDynamics.HybridRigidity.Identity
public import LeanLibrary.ComplexDynamics.HybridRigidity.Marked

/-!
# Uniqueness of hybrid straightening on connected filled Julia sets

See A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*,
Theorem 1(b) and the corollaries of Proposition 6 on pp. 303–304.

* `hybrid_rigidity` gives the affine representative of a polynomial germ.
* `straightening_unique` compares two local charts in any fixed degree ≥ 2.
* `Chart.degree_eq` recovers the degree from topological data alone.
* `straightening_rigidity` therefore permits the two degrees to be specified separately.
* `quadratic_unique` identifies both the parameter and the whole trace.
* `marked_unique` accepts the plane charts of `MarkedStraightening.Straightens`
  with analytic hybrid and orientation data. The version `marked_unique_of_mem`
  only needs membership in the Mandelbrot set of the first parameter.
* `identity_chart` realizes the hypotheses in arbitrary degree at least two.

These are uniqueness results. Construction of a straightening is separate.
-/
