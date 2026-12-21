module

public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Defs

public section

namespace LeanLibrary.RoomPhaseRigidity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue
open LeanLibrary.InteriorRooms
open LeanLibrary.ClosedReturnMap LeanLibrary.ParabolicRoots LeanLibrary.PeriodicPointAccess
open LeanLibrary.PetalPhases
open LeanLibrary.PrimitiveAccessPair

theorem select_room_limit {c : ℂ} {U : Set ℂ} {n : ℕ} (ho : IsOpen U)
    (hb : TauCeti.IsLocallyBoundedOn (orbitFamily c n) U) : ∃ F, RoomLimit c n U F := by
  -- BEGIN PROOF
  have hd (i : ℕ) : DifferentiableOn ℂ (orbitFamily c n i) U :=
    ((differentiable_quadraticMap c).iterate (n * i)).differentiableOn
  obtain ⟨φ, F, hφ, hF, hl⟩ := TauCeti.montel ho hd hb
  exact ⟨F, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hF, φ, hφ,
    fun z hz => hl.tendsto_at hz⟩
  -- END PROOF

end LeanLibrary.RoomPhaseRigidity
