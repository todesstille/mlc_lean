module

public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Defs

public section

namespace LeanLibrary.FiniteAngularArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.AccessInterval
open LeanLibrary.RoomAngles
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder
open LeanLibrary.InvariantHalf
open LeanLibrary.TrappedReturn
open LeanLibrary.CriticalSymmetry
open LeanLibrary.BoundaryHalves
open LeanLibrary.BoundaryArcGap

theorem short_interval {F : Set ℂ} {a b : ℝ} (hf : F.Finite) (hab : a < b)
    (hu : b < a+1) (r : ℝ) (hr : r = a ∨ r = b) :
    ∃ S : Set ℝ, IsConnected S ∧ S ⊆ Ioo a b ∧ r ∈ closure S ∧ Disjoint (direction '' S) F := by
  -- BEGIN PROOF
  have hc : Continuous direction := by
    unfold direction
    fun_prop
  have ho : IsOpen (F \ {direction r})ᶜ := (hf.subset sdiff_subset).isClosed.isOpen_compl
  have hm : direction r ∈ (F \ {direction r})ᶜ := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hm))
  have hr' : r ∈ Icc a b := by rcases hr with rfl | rfl <;> simp [hab.le]
  have hleft : a ≤ r := hr'.1
  have hright : r ≤ b := hr'.2
  have hlt : max a (r - ε) < min b (r + ε) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let S := Ioo (max a (r - ε)) (min b (r + ε))
  have hsub : S ⊆ Ioo a b := fun t ht =>
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨S, isConnected_Ioo hlt, hsub, ?_, ?_⟩
  · change r ∈ closure (Ioo _ _)
    rw [closure_Ioo hlt.ne]
    exact ⟨max_le hleft (by linarith), le_min hright (by linarith)⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hz
    have htb : t ∈ ball r ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have ht' := hsub ht
    have hta : a < t := ht'.1
    have hbt : t < b := ht'.2
    have hn : direction t ≠ direction r := by
      intro he
      have hs := position_unique (a := t - a) (b := r - a)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by rw [angle_ratio, angle_ratio, he])
      rcases hr with rfl | rfl <;> linarith
    exact hball htb ⟨hz, hn⟩
  -- END PROOF

end LeanLibrary.FiniteAngularArc
