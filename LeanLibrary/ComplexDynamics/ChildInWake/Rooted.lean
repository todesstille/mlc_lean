module

public import LeanLibrary.ComplexDynamics.ChildInWake.Defs

public section

namespace LeanLibrary.ChildInWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters
open LeanLibrary.SatelliteWakeMark
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicWake LeanLibrary.RadialBranch

theorem child_properties {n : ℕ} {H : Set ℂ} {r : ℂ} (h : IsRoot n H r) :
    IsPreconnected H ∧ H ⊆ mandelbrotSet ∧ r ∉ H ∧ closure H ⊆ mandelbrotSet := by
  -- BEGIN PROOF
  obtain ⟨a, _, rfl⟩ := h.1
  have ho : IsOpen (region n a) := (locus_open n).connectedComponentIn
  have hs : region n a ⊆ mandelbrotSet :=
    (connectedComponentIn_subset (locus n) a).trans ((locus_interior n).trans interior_subset)
  have hr := h.2.1
  rw [frontier, ho.interior_eq] at hr
  exact ⟨isPreconnected_connectedComponentIn, hs, hr.2,
    closure_minimal hs isCompact_mandelbrotSet.isClosed⟩
  -- END PROOF

end LeanLibrary.ChildInWake
