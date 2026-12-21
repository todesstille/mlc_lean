module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Defs

public section

namespace LeanLibrary.UniformTimeJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants

theorem axis_jump {n q : ℕ} {P Z : ℂ → ℂ}
    (he : ∀ᶠ t in 𝓝 (0:ℂ), movingFactor n P Z (t,0) = (1+t)^q)
    (hd : HasDerivAt (fun t : ℂ => powerJump q ((1+t)^q)) ((q:ℂ)^2) 0) :
    HasDerivAt (fun t : ℂ => jumpMap n q P Z (t,0)) ((q:ℂ)^2) 0 := by
  -- BEGIN PROOF
  apply hd.congr_of_eventuallyEq
  refine he.mono fun t ht => ?_
  change powerJump q (movingFactor n P Z (t, 0)) = powerJump q ((1 + t)^q)
  exact congrArg (powerJump q) ht
  -- END PROOF

end LeanLibrary.UniformTimeJet
