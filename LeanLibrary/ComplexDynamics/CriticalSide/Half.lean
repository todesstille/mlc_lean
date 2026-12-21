module

public import LeanLibrary.ComplexDynamics.CriticalSide.Defs

public section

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

theorem cut_not_half {g : ℂ → ℂ} {c x u v : ℂ} {d : ℝ} (h : Cut c g x u v)
    (hd : angularWidth u v d) : d ≠ 1/2 := by
  -- BEGIN PROOF
  intro he
  subst d
  have ht := half_turn (-(1 / 2 : ℝ))
  have hz : direction 0 = 1 := by simp [direction]
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, hz] at ht
  have hdir : direction (-(1 / 2 : ℝ)) = -1 := by
    simpa only [neg_neg] using (congrArg (fun z : ℂ => -z) ht).symm
  have hv : v ≠ 0 := by
    intro hv
    simpa [hv] using h.pair.right.unit
  have huv : u = -v := by
    simpa only [neg_one_mul] using (div_eq_iff hv).mp (hd.2.2.trans hdir)
  have hl := h.pair.left.landing
  rw [huv] at hl
  exact opposite_tip h.pair.nonzero (landing_unique hl (negative_end h.pair.right).landing)
  -- END PROOF

end LeanLibrary.CriticalSide
