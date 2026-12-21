module

public import LeanLibrary.ComplexDynamics.SatelliteSector.Defs

public section

namespace LeanLibrary.SatelliteSector

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays

theorem branch_rotation {n : ℕ} {a b : ℝ} {r x : ℂ} {θ : ℚ} {f : ℂ → ℂ}
    (hf : WakeBranch a b r x n f) (hv : value n (r,x) = rotation θ) :
    deriv ((quadraticMap r)^[n]) (f r) = rotation θ := by
  -- BEGIN PROOF
  rw [hf.center]
  exact hv
  -- END PROOF

end LeanLibrary.SatelliteSector
