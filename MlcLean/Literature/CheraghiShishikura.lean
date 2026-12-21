module

public import LeanLibrary.ComplexDynamics.InouShishikura.SecondDerivative
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Result
public import LeanLibrary.ComplexDynamics.LiftBounds.Result

/-!
# Normalized maps and logarithmic lifts

Results related to Lemmas 3.10 and 3.12 of Cheraghi and Shishikura,
*Satellite renormalization of quadratic polynomials*. The derivative
disk gives the two norm bounds on the enlarged analytic class.
For the separate question about Lemma 3.13, import
`MlcLean.Counterexamples.CheraghiShishikura`.
-/

public section
namespace MlcLean.Literature.CheraghiShishikura

export LeanLibrary.InouShishikura (secondDeriv_disk lemma_3_10)
export LeanLibrary.CriticalOrbit (lemma_3_10_a both_parts)
export LeanLibrary.LiftBounds (lemma_3_12)

end MlcLean.Literature.CheraghiShishikura
