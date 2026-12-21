module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Result
public import LeanLibrary.ComplexDynamics.ProjectedComparison.Result

/-!
# What is compared in the logarithmic lift?

`Violation` tests both candidate estimates for a common lift coordinate.
It includes exterior membership and validity for each parameter.
`full_exterior_counterexample` uses positive angles arbitrarily close
to zero and gives violations at heights of both signs. The witness
coordinate and smaller angle may differ between the two heights.

`projected_comparison` bounds the difference of the increments with
a separate term for the distance between the projections.
`matched_projection` is the case of equal projections.

For the comparison with Lemma 3.13 of arXiv:1509.07843, inspect the precise
domains in `Valid` and `Pair`. No conclusion about Theorem D is drawn here.
-/

public section
namespace MlcLean.Counterexamples.CheraghiShishikura

export LeanLibrary.FixedCoordinateComparison (Valid Violation full_exterior_counterexample)
export LeanLibrary.ProjectedComparison (projected_comparison matched_projection)

end MlcLean.Counterexamples.CheraghiShishikura
