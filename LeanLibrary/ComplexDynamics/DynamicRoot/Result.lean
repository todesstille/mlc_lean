module

public import LeanLibrary.ComplexDynamics.DynamicRoot.First
public import LeanLibrary.ComplexDynamics.DynamicRoot.Iterate
public import LeanLibrary.ComplexDynamics.DynamicRoot.Return
public import LeanLibrary.ComplexDynamics.DynamicRoot.Reset
public import LeanLibrary.ComplexDynamics.DynamicRoot.Shift
public import LeanLibrary.ComplexDynamics.DynamicRoot.ReturnCut

public section
noncomputable section

namespace LeanLibrary.DynamicRoot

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

variable {ι : Type} [Fintype ι] [Nontrivial ι] {c : ℂ} {g : ℂ → ℂ}
    {U : ι → Set ℂ} {σ : ι → ι} {o : ι} {n : ℕ}

theorem dynamic_root_pair (h : RoomCycle c U σ o n) (hr : RayModel c g) :
    ∃ x, Gate c g (U (σ o)) 0 x ∧ (quadraticMap c)^[n] x = x ∧
      ∃ y ∈ frontier (U o), (quadraticMap c)^[n] y = y ∧ ∃ u v, Cut c g y u v := by
  obtain ⟨p,hp,hl⟩ := room_leaf hr h.toRoomFamily
  have ha := pull_leaf h.visit h.distinct (fun _ hi => leaf_before h hp hi) hl
  obtain ⟨hne,hk⟩ := critical_phase h.length (h.period o) h.distinct
  obtain ⟨hx,hg⟩ := exiting_point h hp hne
  have hf := exits_forward h hp
  have hs := return_exit (h.period (σ o)) (single_exit ha) (indexed_iterate hf (σ o) n) hx
  have hy := indexed_iterate hf (σ o) (n-1) hx
  rw [hk] at hy
  obtain ⟨hb,hd⟩ := exit_boundary hp hy
  exact ⟨_,hg,hs,_,hb,move_fixed hs (n-1),hd⟩

end LeanLibrary.DynamicRoot
