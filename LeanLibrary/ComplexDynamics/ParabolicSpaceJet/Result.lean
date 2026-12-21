module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Expansion
public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Slope
public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Identity
public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Coefficient
public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Remainder
public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Shrink

public section
noncomputable section

namespace LeanLibrary.ParabolicSpaceJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet

theorem space_jet {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ}
    (h : RepellingApproach n q c x P Z) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ v in 𝓝 (0:ℂ), ‖jumpMap n q P Z (0,v) - q * petalMonomial q A v‖ ≤
        ε*‖petalMonomial q A v‖ := by
  obtain ⟨B,hc,hb,hf⟩ := factor_at_time_zero h
  obtain ⟨hl,he⟩ := jump_slope q
  refine ⟨B 0,hb,fun _ hε => space_remainder (jump_coefficient h.order hc hb hl he) ?_ hε⟩
  filter_upwards [hf] with v hv
  unfold jumpMap
  rw [hv]
  exact relative_factor hb rfl

end LeanLibrary.ParabolicSpaceJet
