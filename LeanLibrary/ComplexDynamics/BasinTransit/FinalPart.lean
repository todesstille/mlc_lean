module

public import LeanLibrary.ComplexDynamics.BasinTransit.Stability

/-! BasinTransit — FinalPart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BasinTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

def stage (u v : ℕ → ℂ) (J n : ℕ) :=
  change n (sample u n) (v n) (n+1-J)

theorem final_part (hn : 0 < n) (hJ : J ≤ m) (hm : m ≤ n) (hR : 1 ≤ R)
    (hi : 0 ≤ flight n (n+1-m)) (ho : 16*R*flight n (n+1-J) ≤ 1)
    (hc : ‖driver n c‖ ≤ R/8) (hd : ‖driver n d‖ ≤ R/8)
    (hw : ‖change n c w (n+1-m)‖ ≤ R/8) (hz : ‖change n d z (n+1-m)‖ ≤ R/8) :
    ‖change n c w (n+1-J) - change n d z (n+1-J)‖ ≤
      2*(‖change n c w (n+1-m) - change n d z (n+1-m)‖+(m:ℝ)/n*R) := by
  have hk : n+1-m ≤ n+1-J := by omega
  have hh (i : ℕ) (h : i ≤ n+1-J) :
      16*R*(flight n i-flight n (n+1-m)) ≤ 1 := by
    refine le_trans ?_ ho
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hi).trans (flight_mono n h)) (by linarith)
  have he : -(1:ℝ)/4 ≤ flight n (n+1-m) := by linarith
  refine (short_stability hn hk he hR (hh _ le_rfl)
    (fun i hi' hi'' => (controlled hn hi' (by omega) he hR (hh _ hi'') hc hw).1)
    (fun i hi' hi'' => (controlled hn hi' (by omega) he hR (hh _ hi'') hd hz).1)).trans ?_
  have h₀ : (0:ℝ) ≤ (↑(n+1-J):ℝ)-↑(n+1-m) := sub_nonneg.mpr (by exact_mod_cast hk)
  have h₁ : (↑(n+1-J):ℝ)-↑(n+1-m) ≤ m := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n+1-J ≤ m+(n+1-m) by omega)
  have h₂ : ‖driver n c-driver n d‖ ≤ R := by linarith [norm_sub_le (driver n c) (driver n d)]
  gcongr

theorem fixed_offset (J : ℕ) (R : ℝ) (hJ : 16*R*out J < 1) :
    ∀ᶠ j in nested, 0 < j.2 ∧ J ≤ j.1 ∧ j.1 ≤ j.2 ∧
      0 ≤ flight j.2 (j.2+1-j.1) ∧ 16*R*flight j.2 (j.2+1-J) ≤ 1 := by
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop J] with m hm
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m,
    (out_limit m).eventually (lt_mem_nhds (out_pos m)),
    ((out_limit J).const_mul (16*R)).eventually (gt_mem_nhds hJ)] with n hn h₁ h₂ h₃
  exact ⟨hn,hm,h₁,h₂.le,h₃.le⟩

end LeanLibrary.BasinTransit
