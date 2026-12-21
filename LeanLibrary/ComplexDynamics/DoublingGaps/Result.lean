module

public import LeanLibrary.ComplexDynamics.DoublingGaps.Positive
public import LeanLibrary.ComplexDynamics.DoublingGaps.Wrap
public import LeanLibrary.ComplexDynamics.DoublingGaps.Angles
public import LeanLibrary.ComplexDynamics.DoublingGaps.Injective
public import LeanLibrary.ComplexDynamics.DoublingGaps.Square
public import LeanLibrary.ComplexDynamics.DoublingGaps.Pullback

public section
noncomputable section

namespace LeanLibrary.DoublingGaps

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

variable {g : ℂ → ℂ} {c x u v w : ℂ} {S : Set ℂ} {A : ℂ → ℝ}

theorem ordered_rays (hx : x ≠ 0) (h : ∀ a ∈ S, RayEnd c g a x)
    (hm : MapsTo (fun z : ℂ => z^2) S S) : OrderedAngles S (angularLift g x) := by
  have hn : 2*x ≠ 0 := mul_ne_zero two_ne_zero hx
  refine ⟨fun _ ha _ hb => lifted_semicircle (h _ ha) (h _ hb) hx,?_,?_⟩
  · intro a ha b hb he
    exact argument_injective hn (h _ ha).unit (h _ hb).unit (lift_exp (h _ ha) hx)
      (lift_exp (h _ hb) hx) he
  · intro a ha b hb
    have hna : a ≠ 0 := norm_pos_iff.mp (by rw [(h a ha).unit]; exact zero_lt_one)
    have hnb : b ≠ 0 := norm_pos_iff.mp (by rw [(h b hb).unit]; exact zero_lt_one)
    obtain ⟨k,hk⟩ := doubling_relation hn hna hnb (lift_exp (h _ hb) hx)
      (lift_exp (h _ ha) hx) (lift_relation hx (h _ ha) (h _ hb) (h _ (hm ha)) (h _ (hm hb)))
    exact ⟨k,by rw [Complex.sub_im] at hk; exact hk⟩

theorem smaller_gap (h : OrderedAngles S A) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hs : A (u^2) < A (v^2)) (ha : A u < A w) :
    ∃ z ∈ S, A u < A z ∧ A z - A u < A (v^2) - A (u^2) :=
  gap_pullback h hu hv hw hs ha (fun _ _ _ => positive_case) (fun _ _ _ _ => wrapped_case)

end LeanLibrary.DoublingGaps
