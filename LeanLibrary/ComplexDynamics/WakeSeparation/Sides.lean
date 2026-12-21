module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem outside_formula {a b : ℝ} {m : ℕ} {r : ℂ} (h : WakeData a b m r) :
    (openWake a b r)ᶜ = wakeBoundary a b r ∪ otherWake a b r ∧
      IsOpen (otherWake a b r) ∧ (otherWake a b r).Nonempty ∧ (openWake a b r).Nonempty := by
  -- BEGIN PROOF
  obtain ⟨c, x, g, hg, hc⟩ := h.witness
  obtain ⟨he, hd, hU, hV⟩ := wake_sides hg hc h.left h.right
  refine ⟨?_, (boundary_closed h.left h.right).isOpen_compl.connectedComponentIn, hV, hU⟩
  ext z
  constructor
  · intro hz
    by_cases hzB : z ∈ wakeBoundary a b r
    · exact Or.inl hzB
    · have hzu : z ∈ openWake a b r ∪ otherWake a b r := he ▸
        (show z ∈ (wakeBoundary a b r)ᶜ from hzB)
      exact Or.inr (hzu.resolve_left hz)
  · rintro (hzB | hzV) hzU
    · exact (connectedComponentIn_subset _ _ hzU : z ∈ (wakeBoundary a b r)ᶜ) hzB
    · exact Set.disjoint_left.mp hd hzU hzV
  -- END PROOF

end LeanLibrary.WakeSeparation
