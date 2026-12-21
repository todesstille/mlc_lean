module

public import LeanLibrary.ComplexDynamics.MilnorPullback.Lift
public import LeanLibrary.ComplexDynamics.MilnorPullback.Choose
public import LeanLibrary.ComplexDynamics.MilnorPullback.Domain
public import LeanLibrary.ComplexDynamics.MilnorPullback.Windows
public import LeanLibrary.ComplexDynamics.MilnorPullback.Backward

public section
noncomputable section

namespace LeanLibrary.MilnorPullback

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m i : ℕ} {D : Set ℂ}

theorem piece_step (h : CharacteristicGap c g x a b m) (hi : i < m)
    (k : ReturnPiece c g x a b m (i+1) D) :
    ∃ U, ReturnPiece c g x a b m i U := by
  obtain ⟨T,ht,hw⟩ := select_sheet h (window_preimage h k hi)
  exact ⟨_,inductive_branch h k hi ht,inductive_windows h k ht hw⟩

theorem return_pieces (h : CharacteristicGap c g x a b m) :
    ∀ j ≤ m, ∃ U, ReturnPiece c g x a b m j U :=
  backwards_exists (P := ReturnPiece c g x a b m)
    ⟨_,terminal_piece h (last_scale a b m)⟩ (fun _ hi _ k => piece_step h hi k)

theorem milnor_return (h : CharacteristicGap c g x a b m) :
    ∃ U ⊆ characteristicSector g x a b,
      DegreeTwoOn ((quadraticMap c)^[m+1]) U (characteristicSector g x a b) c ∧
      U ∩ outside c = twoWindows g a b ((b-a)/(2:ℝ)^(m+1)) ∧
      ∀ z ∈ U, connectedComponentIn
        (((quadraticMap c)^[m+1]) ⁻¹' characteristicSector g x a b) z = U := by
  obtain ⟨U,hu⟩ := return_pieces h 0 (Nat.zero_le _)
  have he := stage_degree h hu
  rw [Nat.sub_zero] at he
  refine ⟨U,initial_side h hu,he,?_,fun _ hz => return_component he hz⟩
  simpa only [stageWindows,windowScale,angleAfter,pow_zero,one_mul] using hu.windows

end LeanLibrary.MilnorPullback
