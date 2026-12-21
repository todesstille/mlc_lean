module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Fixed

/-! PanelCalibration — Result. -/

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

/-- With the physical samples in hand the delay tends to the integer, for
any approach to the nonzero fixed point of the child. -/
theorem anchored (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ)
    (hc : Input (restriction φ) v) (hv : turn (-angle h a s) = turn v)
    (hd : ‖s * angle h a s - m‖ ≤ 1/100) :
    Tendsto (delay s (angle h a s) l E φ) (𝓝 (fixedPt (restriction φ) v)) (𝓝 (m:ℂ)) := by
  obtain ⟨hn,hl⟩ := fixed_location hc
  have hh := delay_cont q g (locally_active g.normal (by rw [hv];exact hc.window_mem)
    (show fixedPt (restriction φ) v ∈ puncturedLocal from ⟨hl,hn⟩))
  exact (second q g f hm ht hs hc hv hd) ▸ hh.tendsto

theorem digit_bound (hs : Sign s) (hd : -b = v - k)
    (hu : s * k = (k.natAbs:ℂ)) (hv : ‖v‖ ≤ 1/100) :
    ‖s*b - (k.natAbs:ℂ)‖ ≤ 1/100 := by
  have he : b = (k:ℂ) - v := by linear_combination -hd
  have hn : ‖s‖ = 1 := by rcases hs with rfl|rfl <;> simp
  rw [← hu,he,mul_sub,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,hn,one_mul]
  exact hv

theorem digit (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hc : Input (restriction φ) v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ)) :
    turn (-angle h a s) = turn v ∧
    Tendsto (delay s (angle h a s) l E φ) (𝓝 (fixedPt (restriction φ) v))
      (𝓝 (k.natAbs:ℂ)) := by
  have hv : turn (-angle h a s) = turn v := by
    rw [hd,turn,turn,mul_sub,Complex.exp_sub,mul_comm kappa (k:ℂ)]
    unfold kappa
    rw [Complex.exp_int_mul_two_pi_mul_I,div_one]
  exact ⟨hv,anchored q g f hm ht hs hc hv (digit_bound q.sign hd hu hc.small)⟩

end LeanLibrary.PanelCalibration
