module

public import LeanLibrary.ComplexDynamics.OrderedReturn.Defs

public section

namespace LeanLibrary.OrderedReturn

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
open LeanLibrary.CyclicOrder
open LeanLibrary.MonotoneExpansion

theorem expanding_trajectory {S : Set ℂ} {F : ℂ → ℂ} {f : ℂ → ℝ} {v : ℂ} {D : ℝ} (hd : 1 < D)
    (hm : MapsTo F S S) (hb : ∀ x ∈ S, 0 ≤ f x ∧ f x < 2*Real.pi)
    (hs : ∀ x ∈ S, angularStep D (f x) (f (F x))) (hv : v ∈ S) :
    ¬ (StrictMono (fun n : ℕ => f (F^[n] v)) ∨ StrictAnti (fun n : ℕ => f (F^[n] v))) := by
  -- BEGIN PROOF
  let a := fun n : ℕ => f (F^[n] v)
  intro h
  have ha : Monotone a ∨ Antitone a := h.imp StrictMono.monotone StrictAnti.antitone
  have hj : Injective a := h.elim StrictMono.injective StrictAnti.injective
  obtain ⟨n, he⟩ := monotone_expansion hd (fun n => hb _ (hm.iterate n hv)) ha (fun n => by
    change angularStep D (f (F^[n] v)) (f (F^[n + 1] v))
    rw [Function.iterate_succ_apply']
    exact hs _ (hm.iterate n hv))
  exact Nat.succ_ne_self n (hj he)
  -- END PROOF

end LeanLibrary.OrderedReturn
