module

public import LeanLibrary.ComplexDynamics.ParabolicTails.Defs

public section

namespace LeanLibrary.ParabolicTails

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit

theorem distance_gap {x y : ℂ} {ε : ℝ} {b d : ℕ → ℂ}
    (hx : Tendsto b atTop (𝓝 x)) (hy : Tendsto d atTop (𝓝 y))
    (hg : ∀ i, ε < dist (b i) (d i)) : ε ≤ dist x y := by
  -- BEGIN PROOF
  exact ge_of_tendsto (hx.dist hy) (Eventually.of_forall fun i => (hg i).le)
  -- END PROOF

end LeanLibrary.ParabolicTails
