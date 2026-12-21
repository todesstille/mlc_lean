module

public import LeanLibrary.ComplexDynamics.RightAccess.RealAxis

/-! RightAccess — Select. -/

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

theorem select (hd : Tendsto d atTop atTop) (ha : Tendsto ρ atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, free B (d n) (ρ n)) :
    ∃ (l : ℕ → ℕ) (g : ℂ → ℂ), StrictMono l ∧
      AnalyticOnNhd ℂ g (ball 0 B) ∧ MapsTo g (ball 0 B) (filled (1/4)) ∧
      ∀ p ∈ ball (0:ℂ) B, ∀ y : ℕ → ℂ, Tendsto y atTop (𝓝 p) →
        Tendsto (fun n => point (d (l n)) (ρ (l n)) (y n)) atTop (𝓝 (g p)) := by
  have hn := (tendsto_natCast_atTop_atTop.comp hd).eventually (eventually_gt_atTop B)
  have he := ha.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 16)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.and (hn.and he))
  let p (n : ℕ) := N+n
  have hp : StrictMono p := fun i j h => Nat.add_lt_add_left h _
  let F (i : ℕ) := point (d (p i)) (ρ (p i))
  have hm (i : ℕ) := hN (p i) (Nat.le_add_right _ _)
  have hb : TauCeti.IsLocallyBoundedOn F (ball 0 B) := TauCeti.isLocallyBoundedOn_def.mpr
    (fun K hK _ => ⟨64,fun i t ht =>
      upper_bound (norm_one (α := ℂ)) ((hm i).1 t (hK ht)) (hm i).2.2.le⟩)
  obtain ⟨s,g,hs,hg,hu⟩ := TauCeti.montel isOpen_ball
    (fun i => motion (hm i).2.1 (hm i).1) hb
  refine ⟨p ∘ s,g,hp.comp hs,hg.analyticOnNhd isOpen_ball,?_,?_⟩
  · intro t ht
    have hc := to_cusp (hd.comp (hp.comp hs).tendsto_atTop)
      (tendsto_const_nhds (x := t))
    have hh := continuous_green_pair.continuousAt.tendsto.comp
      (hc.prodMk_nhds (hu.tendsto_at ht))
    apply potential_zero.mp
    refine tendsto_nhds_unique hh ((ha.comp (hp.comp hs).tendsto_atTop).congr ?_)
    exact fun i =>
      (upper_height (norm_one (α := ℂ)) ((hm (s i)).1 t ht)).symm
  · intro t ht y hy
    exact hu.tendsto_comp (hg.continuousOn t ht) ht
      (tendsto_nhdsWithin_iff.mpr ⟨hy,hy.eventually (isOpen_ball.mem_nhds ht)⟩)

end LeanLibrary.RightAccess
