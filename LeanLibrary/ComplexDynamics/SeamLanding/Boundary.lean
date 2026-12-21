module

public import LeanLibrary.ComplexDynamics.SeamLanding.Shift

/-! SeamLanding — Boundary. -/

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

theorem shifted_trap (hp : 0 < p) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun n => tip p (d n)) atTop (𝓝 c)) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hb : f c = tip p (n+1))
    (hv : MapsTo f (ball c r) projected)
    (hi : ∀ z ∈ ball c r, full (f z) = z - c + tip p n)
    (hsmall : ∀ z ∈ closedBall c (r/2), dist c (f z) < r/4)
    (ha : ∀ v, dist c (imageLink p n v) < r/4) : c ∈ projected := by
  let g (z : ℂ) := z - tip p n + c
  have hn : dist c (tip p n) < r/4 := by simpa only [tip_one] using ha 1
  have hm : MapsTo g (closedBall c (r/4)) (closedBall c (r/2)) := by
    intro z hz
    have hh : dist (g z) c = dist z (tip p n) := by simp [g,dist_eq_norm]
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z c (tip p n)])
  have hk := hm.mono_right (closedBall_subset_ball (show r/2 < r by linarith))
  have hg : Continuous g := by unfold g; fun_prop
  refine traps (n := n) hp.ne' hd ht (isCompact_closedBall c (r/4))
    (hf.continuousOn.comp hg.continuousOn hk) ?_ (hv.comp hk) ?_ ?_ ?_
  · intro z hz
    rw [comp_apply,hi _ (hk hz)]
    simp [g]
  · intro z hz
    rw [mem_closedBall,dist_comm]
    exact (hsmall _ (hm hz)).le
  · intro v
    rw [mem_closedBall,dist_comm]
    exact (ha v).le
  · simpa [g]

/-- At a missing domain point, disk lifts normalized along the accumulating
seams collapse onto that missing point. One of them would then trap the
entire tail in a compact subset of the natural domain. -/
theorem natural (hp : 0 < p) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun n => tip p (d n)) atTop (𝓝 c)) : c ∈ projected := by
  by_contra hb
  have hz : c ∈ regular_values := by
    exact ⟨fun h => hb (Or.inl h),fun h => hb (h.symm ▸ (crit_in_domain 0 : (1:ℂ) ∈ projected))⟩
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp values_open c hz
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hu : ball c (2*r) ⊆ regular_values := by rwa [show 2*r = R by unfold r; ring]
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (ball_mem_nhds c hr))
  let l := fun n => d (n+m)
  have hl : Tendsto l atTop atTop := hd.comp (tendsto_add_atTop_nat m)
  have ht' : Tendsto (fun n => imageLink p (l n) 1) atTop (𝓝 c) := by
    simp only [tip_one]
    exact ht.comp (tendsto_add_atTop_nat m)
  have hg := link_limit hp hl ht'
  choose G hG h0 hD hB he using (fun n => shifted_branch (n := l n) hp hr hu (hm _ (Nat.le_add_left _ _)))
  have htG : Tendsto (fun n => G n c) atTop (𝓝 c) := by
    simp only [h0,← tip_zero]
    exact hg.tendsto_at (mem_univ _)
  have hc := collapse isOpen_ball isPreconnected_ball (fun n => (hG n).differentiableOn)
    hB (mem_ball_self hr) htG (subset_closure (Eventually.of_forall (fun n z hz heq =>
      hb (heq ▸ hD n hz))))
  have hw := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hc
    (closedBall c (r/2)) (closedBall_subset_ball (half_lt_self hr)) (isCompact_closedBall _ _)
  have h4 : 0 < r/4 := by positivity
  obtain ⟨n,hf,ha⟩ := ((Metric.tendstoUniformlyOn_iff.mp hw _ h4).and
    (Metric.tendstoUniformlyOn_iff.mp hg _ h4)).exists
  exact hb (shifted_trap hp hd ht hr (hG n) (h0 n) (hD n) (he n) hf (fun v => ha v (mem_univ v)))

end LeanLibrary.SeamLanding
