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

theorem off_root {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (hc : c ∈ sampleRegion a b m j r) (hn : c ∉ insert r (collisionSet m j)) :
    c ∈ mandelbrotSet ∩ openWake a b r ∧ TestAt a b m j c ∧ c ∉ collisionSet m j := by
  -- BEGIN PROOF
  rcases hc with he | hc
  · exact (hn (Or.inl he)).elim
  · exact ⟨hc.1, hc.2, fun he => hn (Or.inr he)⟩
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
