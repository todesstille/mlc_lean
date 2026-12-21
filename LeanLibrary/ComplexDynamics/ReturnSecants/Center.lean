module

public import LeanLibrary.ComplexDynamics.ReturnSecants.Defs

public section

namespace LeanLibrary.ReturnSecants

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

theorem factor_at_zero {P Z : ℂ → ℂ} {n q : ℕ} {c x : ℂ}
    (h : MovingReturn n q c x P Z)
    (hd : ∀ t, orbitSecant n (P t) (Z t) (Z t) = deriv ((quadraticMap (P t))^[n]) (Z t)) :
    ∀ᶠ t in 𝓝 (0:ℂ), movingFactor n P Z (t,0) = (1+t)^q := by
  -- BEGIN PROOF
  filter_upwards [h.realizes] with t ht
  simpa only [movingFactor, add_zero, hd] using ht.2
  -- END PROOF

end LeanLibrary.ReturnSecants
