module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Neutral
public import LeanLibrary.ComplexDynamics.SatelliteRootData.Short
public import LeanLibrary.ComplexDynamics.SatelliteRootData.Ratio
public import LeanLibrary.ComplexDynamics.SatelliteRootData.Boundary
public import LeanLibrary.ComplexDynamics.SatelliteRootData.Formal
public import LeanLibrary.ComplexDynamics.SatelliteRootData.Lengths

public section
noncomputable section

namespace LeanLibrary.SatelliteRootData

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections

variable {n q : ℕ} {H J : Set ℂ} {θ : ℚ} {r : ℂ}

theorem root_data (hn : 0 < n) (hq : 1 < q) (hl : IsPrimitiveRoot (rotation θ) q)
    (h : Step n q H θ (J,r)) :
    IsRoot (n*q) J r ∧
    ∀ x, UnitTime r x (n*q) →
      minimalPeriod (quadraticMap r) x = n ∧ value n (r,x) = rotation θ := by
  have he := (cycle_iff hn).mp h.2.2
  have hu := (angle_unit hq hl).1
  obtain ⟨hj,hf⟩ := child_frontier h.1 h.2.1.2 (neutral_boundary hn hu he)
  refine ⟨⟨hj,hf,formal_from_angle hn hq hl he⟩,?_⟩
  obtain ⟨z,hz,hv⟩ := he
  intro x hx
  obtain ⟨hm,he'⟩ := neutral_short (neutral_realized hn hu hz hv) hz hx
  exact ⟨hm,he'.trans hv⟩

end LeanLibrary.SatelliteRootData
