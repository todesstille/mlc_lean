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

theorem passes_with_neighborhood {M K E : Set ℂ} {c : ℂ} (hm : IsCompact M)
    (ht : FiniteTest M K E) (hn : K ∈ 𝓝[M] c) : cutCore M c ⊆ K := by
  -- BEGIN PROOF
  have hk : FiniteNeighborhood M c K := ⟨ht.subset, test_compact hm ht, ⟨E, ht.finite, ht.holds⟩, hn⟩
  exact fun _ hy => hy.2 K hk
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
