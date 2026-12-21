module

public import LeanLibrary.ComplexDynamics.CyclicOrder.Range
public import LeanLibrary.ComplexDynamics.CyclicOrder.Translate
public import LeanLibrary.ComplexDynamics.CyclicOrder.Unique
public import LeanLibrary.ComplexDynamics.CyclicOrder.Combine
public import LeanLibrary.ComplexDynamics.CyclicOrder.Order
public import LeanLibrary.ComplexDynamics.CyclicOrder.Injective
public import LeanLibrary.ComplexDynamics.CyclicOrder.Square
public import LeanLibrary.ComplexDynamics.CyclicOrder.Bounds

public section
noncomputable section

namespace LeanLibrary.CyclicOrder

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess
open LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait

variable {S : Set ℂ} {A : ℂ → ℝ} {u v w : ℂ}

theorem wrapped_equal (x y : ℝ) (hx : |x| < 2*Real.pi) (hy : |y| < 2*Real.pi)
    (he : ∃ k : ℤ, y = x + (k : ℝ)*(2*Real.pi)) : wrapAngle y = wrapAngle x := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨j,hj⟩ := wrap_congruent hk wrap_translate
  exact mod_unique (wrap_range hy) (wrap_range hx) hj

theorem offset_injective (h : OrderedAngles S A) (hu : u ∈ S) :
    InjOn (offset A u) S := by
  intro v hv w hw he
  have heq := wrap_inj (h.diameter v hv u hu) (h.diameter w hw u hu) he
  exact h.injective hv hw (by linarith)

theorem square_preserves_order (h : OrderedAngles S A) (hm : MapsTo (fun z : ℂ => z^2) S S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hl : offset A u v < offset A u w) :
    offset A (u^2) (v^2) < offset A (u^2) (w^2) := by
  rw [offset_double h hm hu hv wrapped_equal,offset_double h hm hu hw wrapped_equal]
  apply wrap_order (h.diameter v hv u hu) (h.diameter w hw u hu) _ hl
  rw [sub_sub_sub_cancel_right]
  exact h.diameter v hv w hw

end LeanLibrary.CyclicOrder
