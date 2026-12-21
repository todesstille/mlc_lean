module

public import LeanLibrary.ComplexDynamics.BackwardHeight.Defs

public section

namespace LeanLibrary.BackwardHeight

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
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier

theorem height_continuous {a : ℝ → ℂ} {A : ℂ} (ha : A ≠ 0) (q : ℕ)
    (hc : ContinuousOn a (Ioi 0)) (hn : ∀ t : ℝ, 0 < t → a t ≠ 0) :
    ContinuousOn (fun t => (petalRecip q A (a t)).re) (Ioi 0) := by
  -- BEGIN PROOF
  have hm : ContinuousOn (fun t => petalMonomial q A (a t)) (Ioi 0) :=
    continuousOn_const.mul (hc.pow q)
  have hr : ContinuousOn (fun t => petalRecip q A (a t)) (Ioi 0) :=
    hm.inv₀ (fun t ht => monomial_nonzero ha (hn t ht) q)
  exact Complex.continuous_re.comp_continuousOn hr
  -- END PROOF

end LeanLibrary.BackwardHeight
