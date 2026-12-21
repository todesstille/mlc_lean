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

theorem match_value {p q : ℕ} {c x l : ℂ} {F G : ℂ → ℂ}
    (hp : Branch p c x l F) (hq : Branch (p*q) c x 1 G) : F l = G 1 := by
  -- BEGIN PROOF
  exact hp.base.trans hq.base.symm
  -- END PROOF

end LeanLibrary.SatellitePath
