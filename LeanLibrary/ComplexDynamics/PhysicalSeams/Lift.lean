module

public import LeanLibrary.ComplexDynamics.PhysicalSeams.Section

/-! PhysicalSeams — Lift. -/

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

theorem match_tail (hp : p ≠ 0) (hf : ContinuousOn f U)
    (hi : ∀ z ∈ U, mark (f z) = z)
    (ha : ∀ m ≥ n, ∀ v, imageLink p m v ∈ U) (hb : f (tip p n) = node p n) :
    ∀ m ≥ n, ∀ v, f (imageLink p m v) = link p m v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact unique_on_link hp hf hi (ha n le_rfl) hb
  | succ m hm ih =>
    apply unique_on_link hp hf hi (ha _ (by omega))
    rw [← tip_zero,ih,link,arc_zero]
    rfl

theorem finite_landing (hp : 0 < p) (ht : Tendsto (tip p) atTop (𝓝 c)) (hc : c ≠ 0) :
    ∃ x ∈ basin, mark x = c ∧
      TendstoUniformlyOn (link p) (fun _ => x) atTop univ := by
  obtain ⟨_,_,_,he⟩ := fixed hp ⟨id,tendsto_id,ht⟩
  have hh : c ∈ regular_values :=
    free_after (n := 0) (x := c) post_free (fixed_free he hc)
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp values_open c hh
  have hl : TendstoUniformlyOn (imageLink p) (fun _ => c) atTop univ :=
    link_limit hp tendsto_id (v := 1) (by simpa only [tip_one,id_eq] using ht)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hl r hr)
  have ha (m : ℕ) (hm : n ≤ m) (v : J) : imageLink p m v ∈ ball c r := by
    rw [mem_ball,dist_comm]
    exact hn m hm v (mem_univ _)
  have hb : node p n ∈ basin := (node_depth hp.ne' n).1 0 (Nat.succ_pos _)
  obtain ⟨f,hf,h0,hs,hi⟩ := disk_section hu hb (by
    simpa only [tip_one,tip] using ha n le_rfl 1)
  have hm := match_tail hp.ne' hf.continuousOn hi ha h0
  have hcc : c ∈ ball c r := mem_ball_self hr
  refine ⟨f c,hs hcc,hi _ hcc,Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf _ hcc).continuousAt ε hε
  filter_upwards [eventually_ge_atTop n,Metric.tendstoUniformlyOn_iff.mp hl δ hδ]
    with m hm' hh' v hv
  rw [← hm m hm' v,dist_comm]
  exact hd (by rw [dist_comm]; exact hh' v hv)

theorem physical_fixed (hp : p ≠ 0) (hx : x ∈ basin)
    (ht : TendstoUniformlyOn (link p) (fun _ => x) atTop univ) :
    lavaurs (-1) x = x := by
  have hh : Tendsto (node p) atTop (𝓝 x) := by
    simpa only [link,arc_one] using ht.tendsto_at (mem_univ (1:J))
  have hl := (first_entire (-1 + coord x) (mem_univ _)).continuousAt.tendsto.comp
    (((incoming_analytic _ hx).continuousAt.tendsto.comp
      (hh.comp (tendsto_add_atTop_nat 1))).const_add (-1))
  exact tendsto_nhds_unique hl (hh.congr fun n => (row_step hp n).2.1.symm)

end LeanLibrary.PhysicalSeams
