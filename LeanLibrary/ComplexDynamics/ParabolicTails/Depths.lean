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

theorem two_depths {g : ℂ → ℂ} {ε : ℝ} {t s T : ℕ → ℝ} {u : ℕ → ℂ}
    (hl : Tendsto T atTop (𝓝 0)) (ha : ∀ i, FirstArc g ε (T i) (u i) (t i) (s i)) :
    Tendsto t atTop (𝓝 0) ∧ Tendsto s atTop (𝓝 0) := by
  -- BEGIN PROOF
  exact ⟨squeeze_zero (fun i => (ha i).pos.le)
      (fun i => (ha i).order.trans (ha i).bound.le) hl,
    squeeze_zero (fun i => (ha i).pos.le.trans (ha i).order)
      (fun i => (ha i).bound.le) hl⟩
  -- END PROOF

end LeanLibrary.ParabolicTails
