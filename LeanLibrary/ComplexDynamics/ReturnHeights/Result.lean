module

public import LeanLibrary.ComplexDynamics.ReturnHeights.Green
public import LeanLibrary.ComplexDynamics.ReturnHeights.Positive
public import LeanLibrary.ComplexDynamics.ReturnHeights.Powers
public import LeanLibrary.ComplexDynamics.ReturnHeights.Repeat
public import LeanLibrary.ComplexDynamics.ReturnHeights.One
public import LeanLibrary.ComplexDynamics.ReturnHeights.Inside

public section
noncomputable section

namespace LeanLibrary.ReturnHeights

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua

variable {g : ℂ → ℂ} {c x y z : ℂ} {a b : ℝ} {m p : ℕ} {U : Set ℂ}

theorem bounded_returns_filled (h : ExteriorChart c g) (hp : 0 < p)
    (hb : ∀ n : ℕ, potential c (((quadraticMap c)^[p])^[n] z) ≤ 1) :
    z ∈ filled c := by
  by_contra hn
  have ha := outside_positive h (outside_iff.mpr hn)
  refine bounded_powers (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne') ha ?_
  intro n
  rw [← heights_return (fun w => quadratic_height c w p) z n]
  exact hb n

theorem cap_nested (h : ClosedReturn c g x a b m U y) :
    pullDomain ((quadraticMap c)^[m+1]) (closure U) (capSector c x g a b) ⊆
      capSector c x g a b := by
  intro w hw
  refine ⟨closure_mono h.result.subset hw.1,?_⟩
  have he : potential c ((quadraticMap c)^[m+1] w) ≤ 1 := hw.2.2
  rw [quadratic_height] at he
  exact height_back (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) he

end LeanLibrary.ReturnHeights
