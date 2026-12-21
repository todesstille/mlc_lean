module

public import LeanLibrary.ComplexDynamics.SeamLanding.Boundary

/-! SeamLanding — Fixed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamLanding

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

def accumulates (p : ℤ) (c : ℂ) :=
  ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ Tendsto (fun n => tip p (d n)) atTop (𝓝 c)

theorem fixed (hp : 0 < p) (h : accumulates p c) :
    c ∈ projected ∧ ‖c‖ < wall ∧ AnalyticAt ℂ full c ∧ full c = c := by
  obtain ⟨d,hd,ht⟩ := h
  have hc := natural hp hd ht
  have hb := lt_of_le_of_ne (le_of_tendsto ht.norm
    (Eventually.of_forall fun _ => (tip_inside hp _).le)) (wall_free hc)
  have ha := (projected_analytic _ hc).congr (agrees hc).symm
  have hl := link_limit hp hd (v := 1) (c := c) (by simpa only [tip_one] using ht)
  have hl' : Tendsto (fun n => tip p (d n+1)) atTop (𝓝 c) := by
    simpa only [tip_zero] using hl.tendsto_at (mem_univ (0:J))
  exact ⟨hc,hb,ha,tendsto_nhds_unique (ha.continuousAt.tendsto.comp hl')
    (ht.congr fun n => (tip_back hp.ne' _).symm)⟩

theorem fixed_free (h : full c = c) (hc : c ≠ 0) : c ∉ post := by
  rintro (he|⟨j,hj⟩)
  · exact hc he
  apply hc
  apply tendsto_nhds_unique (l := atTop) (f := fun _ : ℕ => c) tendsto_const_nhds
  apply (critical_limit.comp (tendsto_add_atTop_nat j)).congr
  intro n
  dsimp only at hj
  rw [comp_apply,iterate_add_apply,hj]
  exact IsFixedPt.iterate h n

theorem inverse_sequence (hp : 0 < p) (h : accumulates p c) (hc : c ≠ 0) :
    ∃ r > (0:ℝ), ∃ G : ℕ → ℂ → ℂ, (∀ n, AnalyticOnNhd ℂ (G n) (ball c r)) ∧
      (∀ n, G n c = c) ∧ (∀ n z, z ∈ ball c r → full^[n+1] (G n z) = z) ∧
      TendstoLocallyUniformlyOn G (fun _ => c) atTop (ball c r) := by
  obtain ⟨_,hb,_,he⟩ := fixed hp h
  have hf := fixed_free he hc
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp post_compact.isClosed.isOpen_compl c hf
  have hd (n : ℕ) : full^[n+1] c = id c := IsFixedPt.iterate he _
  choose G hG h0 hi using (fun n => pullback post_free isOpen_ball (convex_ball _ _)
    analyticOnNhd_id (show MapsTo id (ball c r) postᶜ from hu) (mem_ball_self hr) (hd n))
  refine ⟨r,hr,G,hG,h0,hi,?_⟩
  have hv (n : ℕ) : MapsTo (G n) (ball c r) projected := by
    intro z hz
    exact Or.inr (valid_lift (Nat.succ_pos n) (by rw [hi _ _ hz]; exact hu hz))
  have hg (n : ℕ) (z : ℂ) (hz : z ∈ ball c r) : full^[n+1] (G n z) ≠ 0 := by
    rw [hi _ _ hz]
    exact fun e => hu hz (Or.inl e)
  apply collapse isOpen_ball isPreconnected_ball (fun n => (hG n).differentiableOn)
    (fun n z hz => (bounded_branch isPreconnected_ball (hG n).continuousOn
      (mem_ball_self hr) (by rwa [h0]) (hv n) z hz).le) (mem_ball_self hr)
    (by simpa only [h0] using (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))))
  obtain ⟨d,_,ht⟩ := h
  apply mem_closure_of_tendsto ht
  refine Eventually.of_forall fun n => no_late_preimage (tendsto_add_atTop_nat 1) hg ?_
  rw [← tip_one]
  exact link_ends hp.ne' _ _

end LeanLibrary.SeamLanding
