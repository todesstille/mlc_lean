module

public import LeanLibrary.ComplexDynamics.SingleCycle.Finite
public import LeanLibrary.ComplexDynamics.SingleCycle.Minimum
public import LeanLibrary.ComplexDynamics.SingleCycle.Empty
public import LeanLibrary.ComplexDynamics.SingleCycle.Predecessor
public import LeanLibrary.ComplexDynamics.SingleCycle.Unique
public import LeanLibrary.ComplexDynamics.SingleCycle.Union

public section
noncomputable section

namespace LeanLibrary.SingleCycle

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

variable {S T U : Set ℂ} {A : ℂ → ℝ}

theorem top_in_subset (h : OrderedAngles S A) (hf : S.Finite) (hs : squareOnto S)
    (ht : T ⊆ S) (hn : T.Nonempty) (ho : squareOnto T) :
    ∃ u ∈ T, topAngle A S u := by
  by_cases hg : (gaps A T S).Nonempty
  · obtain ⟨a,ha,b,hb,hl,hm⟩ := minimal_pair (finite_gaps A hf ht) hg
    obtain ⟨u,hu,rfl⟩ := ho ha
    obtain ⟨v,hv,rfl⟩ := hs hb
    exact ⟨u,hu,top_predecessor h ht hu hv hl hm⟩
  · exact empty_gaps hg hn

theorem invariant_intersection (h : OrderedAngles (S ∪ T) A)
    (hf : S.Finite) (hg : T.Finite) (hn : S.Nonempty) (hm : T.Nonempty)
    (hs : squareOnto S) (ht : squareOnto T) : (S ∩ T).Nonempty := by
  have ho := onto_union hs ht
  obtain ⟨u,hu,ha⟩ := top_in_subset h (hf.union hg) ho subset_union_left hn hs
  obtain ⟨v,hv,hb⟩ := top_in_subset h (hf.union hg) ho subset_union_right hm ht
  have he := unique_top h (Or.inl hu) (Or.inr hv) ha hb
  exact ⟨u,hu,he.symm ▸ hv⟩

end LeanLibrary.SingleCycle
