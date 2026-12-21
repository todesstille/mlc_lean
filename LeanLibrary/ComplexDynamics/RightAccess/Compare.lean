module

public import LeanLibrary.ComplexDynamics.RightAccess.Select

/-! RightAccess — Compare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RightAccess

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}


open LeanLibrary.LeftRay LeanLibrary.RealPassage LeanLibrary.TransitGreen LeanLibrary.TransitOrigin LeanLibrary.FlightVariation
open LeanLibrary.ParameterRoots LeanLibrary.CuspInterior

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.FlightTransport
open LeanLibrary.LiftedFamily LeanLibrary.CriticalShot LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

variable {B : ℝ} {d : ℕ → ℕ} {v : ℕ → ℂ} {ρ : ℕ → ℝ}

theorem compare (hd : Tendsto d atTop atTop) (ha : Tendsto ρ atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, free B (d n) (ρ n))
    (hv : Tendsto v atTop (𝓝 z)) (hz : ‖z‖ < B) (hb : ‖base‖ < B)
    (hl : Tendsto (fun n => point (d n) (ρ n) (v n)) atTop (𝓝 w))
    (hw : w ∈ frontier (filled (1/4))) :
    w.im = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun n => upperRay (reference (d (s n))) 1 (ρ (s n))) atTop (𝓝 w) := by
  obtain ⟨l,g,hs,hg,hm,hu⟩ := select hd ha hf
  have he := tendsto_nhds_unique (hl.comp hs.tendsto_atTop)
    (hu z (mem_ball_zero_iff.mpr hz) _ (hv.comp hs.tendsto_atTop))
  have hg' : g base = w := by
    rcases hg.is_constant_or_isOpen isPreconnected_ball with ⟨b,h⟩|ho
    · exact (h base (mem_ball_zero_iff.mpr hb)).trans
        ((h z (mem_ball_zero_iff.mpr hz)).symm.trans he.symm)
    · exfalso
      apply hw.2
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((ho _ (Subset.refl _) isOpen_ball).mem_nhds
          ⟨z,mem_ball_zero_iff.mpr hz,he.symm⟩) hm.image_subset)
  have hc := (phase_limit.comp hd).comp hs.tendsto_atTop
  have hr := hu base (mem_ball_zero_iff.mpr hb) _ hc
  rw [hg'] at hr
  have ht : Tendsto (fun n => upperRay (reference (d (l n))) 1 (ρ (l n))) atTop (𝓝 w) := by
    simp only [reference_eq]
    exact hr
  refine ⟨tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp ht) (tendsto_const_nhds.congr' ?_),l,hs,ht⟩
  filter_upwards [hs.tendsto_atTop.eventually hf,
    hc.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hb))] with i hi h
  apply Eq.symm
  apply real_ray
  · simp [reference,pow_two]
  · rw [reference_eq]
    exact hi _ h

end LeanLibrary.RightAccess
