module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Result

/-! Boundary limits of a non-degenerate imploded chart (Kapiamba v1, Proposition 2.6). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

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

def twist (e : ℂ) (b r : ℝ) : ℂ := e * Complex.exp (-(r:ℂ) * I / b)

theorem twist_unit (he : ‖e‖ = 1) (b r : ℝ) : ‖twist e b r‖ = 1 := by
  simp [twist,he,Complex.norm_exp,div_ofReal_re]

theorem radial (c e w : ℂ) (hb : 0 < b) :
    chart c e b w = upperRay c (twist e b w.im) (potential c 0 + w.re/b) := by
  rw [← real_point _ _ hb,show b * (potential c 0 + w.re/b - potential c 0) = w.re by
    field_simp; ring]
  unfold chart input twist
  rw [mul_assoc,← Complex.exp_add]
  congr 3
  conv_lhs => rw [← Complex.re_add_im w]
  ring

theorem on_ray (c : ℂ) (he : ‖e‖ = 1) (hb : 0 < b)
    (hw : ∀ s, A s ∈ half) (hi : ∀ s, (A s).im = r) :
    along c (chart c e b ∘ A) := by
  have ht := twist_unit he b r
  intro i
  have hn := LeanLibrary.RayAccumulation.power_direction_norm ht i
  refine ⟨_,hn,fun s _ => ?_⟩
  have hh : potential c 0 < potential c 0 + (A s).re/b :=
    lt_add_of_pos_right _ (div_pos (hw s) hb)
  have hp : potential c 0 < 2^i * (potential c 0 + (A s).re/b) :=
    hh.trans_le (le_mul_of_one_le_left ((show 0 ≤ potential c 0 from
      Polynomial.dynamicalGreen_nonneg (by simp) _).trans hh.le) (one_le_pow₀ (by norm_num)))
  simp only [comp_apply]
  rw [radial _ _ _ hb,hi,upper_iterate ht hh,upper_height hn hp]

theorem shadow (H : Profile d u θ k t h F) (hc : ∀ i, Continuous (W i))
    (hw : ∀ i s, W i s ∈ half) (hi : ∀ i s, (W i s).im = (W i 0).im) :
    ∃ (l : ℕ → ℕ) (P : ℕ → J → ℂ), Tendsto l atTop atTop ∧
      (∀ i, Continuous (P i)) ∧ (∀ i, along (plane (d (l i)) (u (l i))) (P i)) ∧
      ∀ i s, dist (P i s) (F (W i s)) < 1 / ((i:ℝ)+1) := by
  have hex (i : ℕ) : ∃ n ≥ i, ∀ z ∈ range (W i),
      dist (F z) (frame d u θ k n z) < 1 / ((i:ℝ)+1) := by
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_range (hc i))).mp (H.limit.mono (range_subset_iff.mpr (hw i)))
    exact ((eventually_ge_atTop i).and (Metric.tendstoUniformlyOn_iff.mp hu _ (by positivity))).exists
  choose l hl ha using hex
  refine ⟨l,fun i => frame d u θ k (l i) ∘ W i,tendsto_atTop_mono hl tendsto_id,
    fun i => ?_,fun i => ?_,fun i s => ?_⟩
  · exact (regular (H.unit _) (pos_factor _ _) _).continuousOn.comp_continuous (hc i) (hw i)
  · exact on_ray _ (H.unit _) (pos_factor _ _) (hw i) (hi i)
  · rw [dist_comm]; exact ha i _ (mem_range_self s)

end LeanLibrary.LavaursBoundary
