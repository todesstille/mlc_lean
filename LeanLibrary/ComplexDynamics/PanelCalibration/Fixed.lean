module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Branch

/-! PanelCalibration — Fixed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}

theorem calibrated_log (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hb : turn (-angle h a s) ∈ FixedPointSplitting.window)
    (hd : ‖s * angle h a s - m‖ ≤ 1/100) (hx : x ∈ puncturedLocal) :
    branch s (angle h a s) l E φ m x = Complex.log (ratio φ (angle h a s) x) := by
  have hh : ‖-kappa * s * (s * angle h a s - m)‖ < 3 := by
    have hu : ‖s‖ = 1 := by rcases q.sign with rfl|rfl <;> simp
    rw [norm_mul,norm_mul,norm_neg,hu,mul_one]
    nlinarith [kappa_size.2.1,norm_nonneg kappa]
  have hi := (tendsto_const_nhds (x := -kappa * s)).mul
    ((unwrapped q g f hm ht hs).sub (tendsto_const_nhds (x := (m:ℂ))))
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ puncturedLocal := by
    have ho : localDisk ∈ 𝓝 (0:ℂ) :=
      isOpen_ball.mem_nhds (mem_ball_self (by norm_num [QuantitativeInverse.radius]))
    exact (eventually_nhdsWithin_of_eventually_nhds (show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ localDisk from ho)).and
      self_mem_nhdsWithin
  obtain ⟨j,hj,hj'⟩ := (((on_axis q g).eventually he).and
    (hi.norm.eventually (gt_mem_nhds hh))).exists
  exact same_branch q g hb hx hj hj'

theorem fixed_delay (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hb : turn (-angle h a s) ∈ FixedPointSplitting.window)
    (hd : ‖s * angle h a s - m‖ ≤ 1/100) (hx : x ∈ puncturedLocal)
    (hf : twist (restriction φ) (turn (-angle h a s)) x = x) :
    delay s (angle h a s) l E φ x = m := by
  have he : ratio φ (angle h a s) x = 1 := mul_left_cancel₀ (show x ≠ 0 from hx.2)
    (by rw [product g.normal,hf,mul_one])
  have hg := calibrated_log q g f hm ht hs hb hd hx
  rw [branch,he,Complex.log_one] at hg
  have hn : s ≠ 0 := by rcases q.sign with rfl|rfl <;> norm_num
  exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (mul_ne_zero
    (neg_ne_zero.mpr kappa_size.2.2) hn))

theorem second (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ)
    (hc : Input (restriction φ) v) (hv : turn (-angle h a s) = turn v)
    (hd : ‖s * angle h a s - m‖ ≤ 1/100) :
    delay s (angle h a s) l E φ (fixedPt (restriction φ) v) = m := by
  obtain ⟨hn,hl⟩ := fixed_location hc
  apply fixed_delay q g f hm ht hs (by rw [hv];exact hc.window_mem) hd ⟨hl,hn⟩
  rw [hv]
  exact NormalizedTransit.second_fixed hc

end LeanLibrary.PanelCalibration
