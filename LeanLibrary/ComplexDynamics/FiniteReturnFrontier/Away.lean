module

public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Defs

public section

namespace LeanLibrary.FiniteReturnFrontier

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays

theorem missing_outside {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∉ closedWake a b r)
    (hi : sampleRegion a b m j r ⊆ closedWake a b r) :
    (sampleRegion a b m j r)ᶜ ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  have ho : IsOpen (closedWake a b r)ᶜ := (closed_wake_continuum h).1.isClosed.isOpen_compl
  exact mem_of_superset (nhdsWithin_le_nhds (ho.mem_nhds hc)) (compl_subset_compl.mpr hi)
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
