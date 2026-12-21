module

public import LeanLibrary.ComplexDynamics.SeamLanding.Result

/-! Landing in the physical parabolic basin in the repelling case. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSeams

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

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

open LeanLibrary.ShrinkingAccess LeanLibrary.HornContinuation LeanLibrary.HornCovering

variable {U : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.SeamLanding

theorem disk_section (hs : ball c r ⊆ regular_values) (hx : x ∈ basin)
    (hy : mark x ∈ ball c r) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball c r) ∧ f (mark x) = x ∧
      MapsTo f (ball c r) basin ∧ ∀ z ∈ ball c r, mark (f z) = z := by
  obtain ⟨g,hg,h0,he⟩ := lift_turn isOpen_ball (convex_ball _ _) analyticOnNhd_id
    (fun z hz => (hs hz).1) hy (show turn (coord x) = id (mark x) from rfl)
  have hm : MapsTo g (ball c r) HornCovering.free := by
    intro z hz
    change turn (g z) ≠ 1
    rw [he _ hz]
    exact (hs hz).2
  have hh : AnalyticOnNhd ℂ phi (phi ⁻¹' HornCovering.free) := by
    rw [incoming_domain];exact incoming_holo.mono inter_subset_left
  obtain ⟨f,hf,hi,hu,hl⟩ := lift_convex isOpen_ball (convex_ball _ _) incoming_cover hh hg hm hy
    ((phi_near hx).self_of_nhds.trans h0.symm)
  rw [incoming_domain] at hu
  have hv := hu.mono_right (show HornCovering.target ⊆ basin from inter_subset_left)
  refine ⟨f,hf,hi,hv,fun z hz => ?_⟩
  rw [mark,← (phi_near (hv hz)).self_of_nhds,hl _ hz,he _ hz]

theorem unique_on_link (hp : p ≠ 0) (hf : ContinuousOn f U)
    (hi : ∀ z ∈ U, mark (f z) = z)
    (ha : ∀ v, imageLink p n v ∈ U) (hb : f (tip p n) = node p n) :
    ∀ v, f (imageLink p n v) = link p n v := by
  let g := f ∘ imageLink p n
  let h := link p n
  have hg : Continuous g := hf.comp_continuous (continuous_link hp n) ha
  have hh : Continuous h := arc_continuous (row_step hp n).1
  have hl (a : J) (_ : a ∈ (univ : Set J)) :
      ∀ᶠ b in 𝓝[univ] a, g a = h a ↔ g b = h b := by
    rw [nhdsWithin_univ]
    by_cases he : g a = h a
    · have hd : deriv mark (h a) ≠ 0 := by
        rcases link_depth hp n a with hs|hs <;>
          exact (regular_mark hs (Nat.succ_pos _) (nonescaping _).2).2.2
      obtain ⟨V,hV,hj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
        (analytic_mark _ (link_interior hp n a))).mpr hd
      have ha' := hg.continuousAt (x := a)
      rw [ContinuousAt,he] at ha'
      filter_upwards [ha'.eventually hV,hh.continuousAt.eventually hV] with b h₁ h₂
      exact iff_of_true he (hj h₁ h₂ (hi _ (ha b)))
    · filter_upwards [(hg.sub hh).continuousAt.eventually_ne
        (show (g-h) a ≠ 0 from sub_ne_zero.mpr he)] with b hb'
      exact iff_of_false he (sub_ne_zero.mp hb')
  intro v
  have h0 : g 1 = h 1 := by rw [show g 1 = f (imageLink p n 1) from rfl,tip_one,hb]; exact (arc_one _ _).symm
  exact (isPreconnected_univ.induction₂ (fun a b => g a = h a ↔ g b = h b) hl
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ 1) (mem_univ v)).mp h0

end LeanLibrary.PhysicalSeams
