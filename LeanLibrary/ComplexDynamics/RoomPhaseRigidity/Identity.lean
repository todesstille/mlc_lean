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

theorem limit_identity {c a : ℂ} {U P : Set ℂ} {n : ℕ} {F : ℂ → ℂ}
    (hu : Room c U) (hp : Patch c P) (hi : P ⊆ U)
    (h : RoomLimit c n U F) (hl : sampleConverges c a n P) :
    ∀ z ∈ U, F z = a := by
  -- BEGIN PROOF
  obtain ⟨hF, s, hs, hlim⟩ := h
  have he : ∀ z ∈ P, F z = a := by
    intro z hz
    exact tendsto_nhds_unique (hlim z (hi hz)) ((hl z hz).comp hs.tendsto_atTop)
  obtain ⟨z, hz⟩ := hp.connected.nonempty
  have hnear : F =ᶠ[𝓝 z] fun _ => a := by
    filter_upwards [hp.opened.mem_nhds hz] with w hw
    exact he w hw
  exact hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hu.connected.isPreconnected (hi hz) hnear
  -- END PROOF

end LeanLibrary.RoomPhaseRigidity
