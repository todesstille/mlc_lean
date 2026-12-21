module

public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Approximation
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Real
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Difference
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Initial
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Contraction
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Limit
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Analytic
public import LeanLibrary.ComplexDynamics.BottcherUniqueness.Ray

public section
noncomputable section

namespace LeanLibrary.BottcherUniqueness

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding

variable {f g : ℂ → ℂ} {c u : ℂ}

theorem unique_series (hf : ExternalSeries c f) (hg : ExternalSeries c g) :
    EqOn f g unitBall := by
  apply series_agree hf hg
  apply series_agree_near
  apply series_decay
  · exact fun _ hz => series_start_bound hf hg (seed_invariant hz).1
  · exact fun _ hz => neighbor_sum (series_real_near (series_approx hf) hz)
      (series_real_near (series_approx hg) hz)
  · exact fun _ hz => series_difference hf hg (seed_invariant hz).1

theorem unique_rays (hf : ExternalSeries c f) (hg : ExternalSeries c g) (hu : ‖u‖ = 1) :
    EqOn (dynRay f u) (dynRay g u) (Ioi 0) :=
  agree_rays (unique_series hf hg) hu

end LeanLibrary.BottcherUniqueness
