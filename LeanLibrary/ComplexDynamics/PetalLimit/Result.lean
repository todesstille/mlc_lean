module

public import LeanLibrary.ComplexDynamics.PetalLimit.Sample

/-! Recovering analytic convergence throughout the interior half-strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalLimit

open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

variable (d : Samples f S Z G U B)

include d in
theorem interior_limit (hx : 1 < x.re) : Joint U x (Z x) := by
  have hh : x-1 ∈ right := by change 0 < (x-1).re;rw [sub_re,one_re];linarith
  have ho : IsOpen right := isOpen_lt continuous_const continuous_re
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hh)
  have ht := ((d.model.analytic _ (show x ∈ target from hx.le)).continuousAt.tendsto.comp
    (point_limit (x := x)))
  have hs : Tendsto (fun p : ℕ × ℂ => p.2-1) (along x) (𝓝 (x-1)) := point_limit.sub_const 1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [index_limit.eventually (uniform_compact d (isCompact_closedBall _ _) hb (half_pos he)),
    ht.eventually (ball_mem_nhds _ (half_pos he)),hs.eventually (closedBall_mem_nhds _ hr)]
    with p hn hz hu
  have hd := hn _ hu
  rw [add_sub_cancel,← dist_eq_norm] at hd
  change dist (Z p.2) (Z x) < ε/2 at hz
  linarith [dist_triangle (U p.1 p.2) (Z p.2) (Z x)]

include d in
theorem interior_motion (hx : 1 < x.re) : Moves U Z x := by
  have ht : ∀ᶠ z in 𝓝 x, 1 < z.re := continuous_re.continuousAt.eventually (lt_mem_nhds hx)
  refine ⟨d.model.analytic _ hx.le,?_,ht.mono fun _ hy => interior_limit d hy⟩
  have hu : ∀ᶠ z in 𝓝 x, z.re < x.re+1 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [point_limit.eventually (ht.and hu),index_limit.eventually d.analytic,
    index_limit.eventually (d.grows.eventually (eventually_ge_atTop (x.re+1)))] with p hz hn hh
  exact hn _ ⟨hz.1.le,hz.2.le.trans hh⟩

include d in
theorem incoming : StripSeed.Incoming f S Z G U B :=
  ⟨d.based,d.model,d.grows,fun _ hz => interior_motion d hz,d.analytic,d.mark,d.abel⟩

theorem from_normalized (hf : Based f S) (hz : Reference f Z) (hb : Tendsto B atTop atTop)
    (b : Family f S criticalValue (fun n => twist (h n) (turn (α n))) M T)
    (hi : ∀ᶠ n in atTop, LiftIncrement.Input (h n) (α n))
    (hu : ∀ᶠ n in atTop, Normalized (h n) (α n) (B n) (U n)) :
    StripSeed.Incoming f S Z (fun n => twist (h n) (turn (α n))) U B := by
  apply incoming
  refine ⟨hf,hz,hb,fun _ hx => SourceMotion.family_limit b hx,
    hu.mono fun _ hn => hn.analytic,hu.mono fun _ hn => hn.mark,
    hu.mono fun _ hn w hw hw' => (hn.abel w hw (w+1) hw').mpr rfl,?_⟩
  filter_upwards [hi,hu] with n hn hd w hw
  have hh := hd.small _ hw
  rw [norm_mul] at hh
  have hl := (FixedPointSplitting.window_bounds hn.window_mem).2.1
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (U n w))]

end LeanLibrary.PetalLimit
