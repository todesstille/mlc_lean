module

public import LeanLibrary.ComplexDynamics.RootAccess.Opposite
public import LeanLibrary.ComplexDynamics.RootAccess.Fiber
public import LeanLibrary.ComplexDynamics.RootAccess.Periodic
public import LeanLibrary.ComplexDynamics.RootAccess.Ray
public import LeanLibrary.ComplexDynamics.RootAccess.Distinct
public import LeanLibrary.ComplexDynamics.RootAccess.Package

public section
noncomputable section

namespace LeanLibrary.RootAccess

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
open LeanLibrary.FiniteAngularArc
open LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParabolicRoots
open LeanLibrary.CanonicalRays

variable {ι : Type} [Fintype ι] [Nontrivial ι] {c x u : ℂ} {g : ℂ → ℂ}
    {U : ι → Set ℂ} {σ : ι → ι} {o : ι} {n : ℕ}

theorem critical_boundary_cut (h : RoomCycle c U σ o n) (hm : RayModel c g)
    (hx : x ∈ frontier (U o)) (hf : (quadraticMap c)^[n] x = x)
    (hu : RayEnd c g u x) (he : periodicDirection n u) : ∃ v w, Cut c g x v w := by
  obtain ⟨_,_,_,y,hy,hy',hk⟩ := dynamic_root_pair h hm
  by_cases hd : x = y
  · exact hd.symm ▸ hk
  have hn : 0 < n := by have := h.length; omega
  have ha := no_fixed_opposites hn hf hy' hd
  have hb : u ∈ roomAngles g (U o) := ⟨_,hx,hu.unit,hu.landing⟩
  obtain ⟨hs,ho⟩ := order_return h hm hb he.2
  obtain ⟨v,hv,hi⟩ := access_from_cut hk
  have hh : ∀ a ∈ allAccess g y, ∀ b ∈ allAccess g y,
      oneHalf (position u a) (position u b) :=
    fun _ h1 _ h2 => same_boundary_half hm (h.room o) h.first hx hy hd ha hu h1 h2
  have hp := fixed_on_half ho hn he (fun _ hz => room_angle_unit hz) (room_fiber hy)
    (periodic_fiber hm hy') hh
  have hg := gap_of_fixed ho hn he hs (room_fiber hy hi) (hp v hi)
    (distinct_access hu hv hd) (position_edges hu hv hd ha).2
  exact gap_at_boundary hm (h.room o) hx hu hg

theorem critical_two_access (h : RoomCycle c U σ o n) (hm : RayModel c (seriesAt c))
    (hr : Parabolic n c) (hx : x ∈ frontier (U o)) (hf : UnitTime c x n) :
    TwoAccess c x := by
  obtain ⟨⟨u,hu⟩,_,_,hp⟩ := parabolic_all_angles hr hf
  exact cut_to_access (critical_boundary_cut h hm hx hf.2.1
    ⟨hm.trace.chart,hu.1,hu.2⟩ (hp u hu).1)

end LeanLibrary.RootAccess
