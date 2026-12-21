module

public import LeanLibrary.ComplexDynamics.ClosedBranch.Reflection
public import LeanLibrary.ComplexDynamics.ClosedBranch.Regular
public import LeanLibrary.ComplexDynamics.ClosedBranch.Identity
public import LeanLibrary.ComplexDynamics.ClosedBranch.Compose
public import LeanLibrary.ComplexDynamics.ClosedBranch.Choice
public import LeanLibrary.ComplexDynamics.ClosedBranch.Return

public section
noncomputable section

namespace LeanLibrary.ClosedBranch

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m i : ℕ} {D : Set ℂ}

theorem sheet_regularity (h : CharacteristicGap c g x a b m) :
    RegularOnClosure (quadraticMap c) (upperSheet g c x a b m) ∧
    RegularOnClosure (quadraticMap c) (lowerSheet g c x a b m) := by
  have hd := (cut_sheets h).2.2.2
  obtain ⟨hl,hr⟩ := negate_closure (reflected_sector (reverse_data (orbit_pair h m)))
  exact ⟨regular_sheet hd hl,regular_sheet hd.symm hr⟩

theorem regular_step (h : CharacteristicGap c g x a b m) (hi : i < m)
    (k : ReturnPiece c g x a b m (i+1) D)
    (hr : RegularOnClosure ((quadraticMap c)^[m-(i+1)]) D) :
    ∃ U, ReturnPiece c g x a b m i U ∧ RegularOnClosure ((quadraticMap c)^[m-i]) U := by
  obtain ⟨ha,hb⟩ := sheet_regularity h
  obtain ⟨T,ht,hw,hh⟩ := branch_choice h (window_preimage h k hi) ha hb
  exact ⟨_,⟨inductive_branch h k hi ht,inductive_windows h k ht hw⟩,
    regular_iterate hi (regular_composite hh hr (by unfold quadraticMap; fun_prop))⟩

theorem closed_return (h : CharacteristicGap c g x a b m) :
    ∃ U, ReturnPiece c g x a b m 0 U ∧ RegularOnClosure ((quadraticMap c)^[m]) U := by
  have he := backwards_exists (m := m)
    (P := fun i U => ReturnPiece c g x a b m i U ∧ RegularOnClosure ((quadraticMap c)^[m-i]) U)
    ⟨_,terminal_piece h (last_scale a b m),by rw [Nat.sub_self,Function.iterate_zero]; exact regular_identity _⟩
    (fun _ hi _ k => regular_step h hi k.1 k.2) 0 (Nat.zero_le _)
  simpa only [Nat.sub_zero] using he

end LeanLibrary.ClosedBranch
