module

public import LeanLibrary.ComplexDynamics.CriticalSide.Half
public import LeanLibrary.ComplexDynamics.CriticalSide.Small
public import LeanLibrary.ComplexDynamics.CriticalSide.Antipode
public import LeanLibrary.ComplexDynamics.CriticalSide.Injective
public import LeanLibrary.ComplexDynamics.CriticalSide.Image
public import LeanLibrary.ComplexDynamics.CriticalSide.Exterior

public section
noncomputable section

namespace LeanLibrary.CriticalSide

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {U : Set ℂ}

theorem narrow_side (h : Cut c g x u v) (hz : (0:ℂ) ∉ raySector g x u v) :
    ∃ d, angularWidth u v d ∧ d < 1/2 := by
  obtain ⟨d,hd⟩ := cut_width h
  exact ⟨d,hd,narrow_without_zero h hd (cut_not_half h hd) hz⟩

theorem critical_projection (h : Gate c g U 0 x) :
    ∃ u v d, Cut c g x u v ∧ angularWidth u v d ∧ d < 1/2 ∧
      U ⊆ raySector g x u v ∧ (0:ℂ) ∈ raySector g x v u := by
  obtain ⟨_,u,v,hc,hi,hz⟩ := h
  have hn : (0:ℂ) ∉ raySector g x v u :=
    fun ht => Set.disjoint_left.mp (sector_disjoint _ _ _ _) hz ht
  obtain ⟨d,hd,hs⟩ := narrow_side (cut_reverse hc) hn
  exact ⟨_,_,_,cut_reverse hc,hd,hs,hi,hz⟩

theorem univalent_room (h : Gate c g U 0 x) : InjOn (quadraticMap c) (closure U) := by
  obtain ⟨u,v,d,hc,hd,hs,hi,_⟩ := critical_projection h
  exact (injective_in_sector hc (closed_antipode hc hd hs)).mono (closure_mono hi)

end LeanLibrary.CriticalSide
