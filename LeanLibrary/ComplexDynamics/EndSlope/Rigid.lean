module

public import LeanLibrary.ComplexDynamics.EndSlope.Period

/-! Rigidity of an additive translation limit with bounded slope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndSlope

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

theorem zero_strip : (0:ℂ) ∈ strip := by norm_num [strip]

theorem rigid (ha : AnalyticOnNhd ℂ h strip)
    (hp : ∀ z ∈ seam, h (z+1) = h z + b)
    (hl : ∀ z ∈ strip, ∀ w ∈ strip, ‖h z - h w‖ ≤ 2*‖z-w‖)
    (h0 : h 0 = 0) (hz : z ∈ strip) : h z = b*z := by
  have hh : repeats (deriv h) := by
    intro w hw
    have he : (fun t => h (t+1)) =ᶠ[𝓝 w] (fun t => h t + b) := by
      filter_upwards [seam_open.mem_nhds hw] with t ht using hp t ht
    simpa only [deriv_comp_add_const,deriv_add_const] using he.deriv_eq
  have hb (w : ℂ) (hw : w ∈ strip) : ‖deriv h w‖ ≤ 2 := by
    apply norm_deriv_le_of_lip' (by norm_num)
    filter_upwards [strip_open.mem_nhds hw] with t ht using hl t ht w hw
  let c := deriv h 0
  have he (w : ℂ) (hw : w ∈ strip) : deriv h w = c :=
    periodic_const (fun _ hx => (ha _ hx).deriv) hh hb hw zero_strip
  have hlin (w : ℂ) (hw : w ∈ strip) : h w = c*w := by
    let f (z : ℂ) := h z - c*z
    have hd (t : ℂ) (ht : t ∈ strip) : HasDerivAt f 0 t := by
      have hh := (ha t ht).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' t).const_mul c)
      rwa [he t ht,mul_one,sub_self] at hh
    have h' := strip_open.is_const_of_deriv_eq_zero strip_convex.isPreconnected
      (show DifferentiableOn ℂ f strip from fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hw zero_strip
    exact sub_eq_zero.mp (by simpa [f,h0] using h')
  have ht := hp 0 (by norm_num [seam])
  rw [zero_add,h0,zero_add,hlin _ (by norm_num [strip]),mul_one] at ht
  exact ht ▸ hlin z hz

end LeanLibrary.EndSlope
