module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Section

/-! ReturnUniformization — Fill. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnUniformization

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

/-- The selected local section can be shifted to match any one point
in the image. Analytic uniqueness then fills its entire disk. -/
theorem fill (hf : AnalyticOnNhd ℂ F half) (hi : InjOn F half)
    (he : ‖e‖ = 1) (hh : 0 ≤ h) (hg : EqOn (G ∘ F) (output e h) half)
    (hd : IsOpen D) (hc : IsPreconnected D)
    {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g D) (hm : MapsTo g D half)
    (hs : ∀ y ∈ D, output e h (g y) = G y)
    (hw : w ∈ half) (hy : F w ∈ D) : D ⊆ F '' half := by
  have hp := output_shift he hh hw (hm hy) ((hg hw).symm.trans (hs _ hy).symm)
  let f (z : ℂ) := g z + (w - g (F w))
  have hfa : AnalyticOnNhd ℂ f D := fun z hz => (ha z hz).add analyticAt_const
  have hfm : MapsTo f D half := by
    intro z hz
    change 0 < (g z + (w - g (F w))).re
    rw [add_re,hp.1,add_zero]
    exact hm hz
  have hfw : f (F w) = w := add_sub_cancel _ _
  have hx : ∀ᶠ z in 𝓝 w, f (F z) = z := by
    obtain ⟨V,hv,hv'⟩ := local_inj he hh hw
    have hu := (hf _ hw).continuousAt
    have hu' := (hfa _ hy).continuousAt.comp hu
    filter_upwards [hu.eventually (hd.mem_nhds hy),hu'.eventually
      (show V ∈ 𝓝 ((f ∘ F) w) by rw [comp_apply,hfw];exact hv),
      hv,half_open.mem_nhds hw] with z hz hz' hz'' hm'
    refine hv' hz' hz'' ?_
    change output e h (g (F z) + (w - g (F w))) = _
    rw [hp.2,hs _ hz];exact hg hm'
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf w hw)).mp
    ⟨half,half_open.mem_nhds hw,hi⟩
  have ht : F ∘ f =ᶠ[𝓝 (F w)] id := by
    rw [← (hf w hw).hasStrictDerivAt.map_nhds_eq hn]
    exact eventually_map.mpr (hx.mono fun z hz => congrArg F hz)
  have he' := (hf.comp hfa hfm).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_id) hc hy ht
  exact fun z hz => ⟨_,hfm hz,he' hz⟩

end LeanLibrary.ReturnUniformization
