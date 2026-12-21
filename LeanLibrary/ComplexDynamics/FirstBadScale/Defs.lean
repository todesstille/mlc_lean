module

public import LeanLibrary.ComplexDynamics.ParabolicArcExclusion.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

def goodRange (g : ℂ → ℂ) (a T ε : ℝ) :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ t s : ℝ, a ≤ t → t ≤ s → s < T →
    dist (dynRay g u t) (dynRay g u s) ≤ ε

structure FirstArc (g : ℂ → ℂ) (ε T : ℝ) (u : ℂ) (t s : ℝ) : Prop where
  unit : ‖u‖ = 1
  pos : 0 < t
  order : t ≤ s
  bound : s < T
  bad : ε < dist (dynRay g u t) (dynRay g u s)
  good : goodRange g (2*t) T ε

end LeanLibrary.FirstBadScale
