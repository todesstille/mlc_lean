module

public import LeanLibrary.ComplexDynamics.SatellitePath.Defs

public section

namespace LeanLibrary.SatellitePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath

theorem child_rate {q : ℕ} {l : ℂ} {F G J : ℂ → ℂ}
    (hk : Coordinate G 1 J)
    (hi : deriv J (G 1) * deriv G 1 = 1)
    (he : (q:ℂ)^2 * deriv G 1 = -(l*deriv F l)) :
    deriv J (G 1) * (deriv F l * l) = -(q:ℂ)^2 := by
  -- BEGIN PROOF
  have h : deriv F l * l = -(q : ℂ)^2 * deriv G 1 := by
    linear_combination he
  calc
    deriv J (G 1) * (deriv F l * l) =
        -(q : ℂ)^2 * (deriv J (G 1) * deriv G 1) := by rw [h]; ring
    _ = -(q : ℂ)^2 := by rw [hi, mul_one]
  -- END PROOF

end LeanLibrary.SatellitePath
