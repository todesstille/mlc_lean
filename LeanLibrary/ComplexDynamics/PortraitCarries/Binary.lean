module

public import LeanLibrary.ComplexDynamics.PortraitCarries.Defs

public section

namespace LeanLibrary.PortraitCarries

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
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison
open LeanLibrary.FundamentalRayArc
open LeanLibrary.ParabolicRayArc
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum
open LeanLibrary.LiftedPortrait

theorem two_digits {d : ℕ → ℝ} {p : ℕ} (hz : ∀ i, ∃ k : ℤ, d i = k)
    (hd : ∀ i j, d i - d j < 2) (hh : ∃ i < p, 0 < d i) (hl : ∃ i < p, d i < 1) (i : ℕ) :
    d i = 0 ∨ d i = 1 := by
  -- BEGIN PROOF
  obtain ⟨j, _, hj⟩ := hh
  obtain ⟨l, _, hl'⟩ := hl
  obtain ⟨a, ha⟩ := hz j
  obtain ⟨b, hb⟩ := hz l
  obtain ⟨k, hk⟩ := hz i
  have haPos : 0 < a := by
    rw [ha] at hj
    exact_mod_cast hj
  have hbSmall : b < 1 := by
    rw [hb] at hl'
    exact_mod_cast hl'
  have hLower : a - k < 2 := by
    have h := hd j i
    rw [ha, hk] at h
    exact_mod_cast h
  have hUpper : k - b < 2 := by
    have h := hd i l
    rw [hk, hb] at h
    exact_mod_cast h
  have hkDigit : k = 0 ∨ k = 1 := by omega
  rcases hkDigit with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa using hk)
  -- END PROOF

end LeanLibrary.PortraitCarries
