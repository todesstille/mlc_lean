module

public import LeanLibrary.ComplexDynamics.RepellingClock.Error

/-! RepellingClock — Step. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingClock

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess

variable (P : Access) {s : ℝ}

def step (W : ℂ) := P.a / P.f (P.a / W)

theorem inv_inv (x : ℂ) : P.a / (P.a / x) = x := by
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ P.ne]

theorem in_lobe (h : s < w.re) : P.a / w ∈ P.lobe s := by
  change s < (P.a / (P.a/w)).re
  rwa [inv_inv]

theorem step_analytic (hs : P.cut ≤ s) : AnalyticOnNhd ℂ (step P) (rightOf s) := by
  intro W hW
  have hn : W ≠ 0 := by
    have hh := lt_trans (P.cut_pos.trans_le hs) (show s < W.re from hW)
    exact fun h => by simp [h] at hh
  have hz := P.in_disk hs (in_lobe P (w := W) hW)
  have he := P.punctured (s := s+1/2) (by linarith)
    (P.advance hs (in_lobe P (w := W) hW))
  have ha : AnalyticAt ℂ (fun z => P.a/z) W := analyticAt_const.fun_div analyticAt_id hn
  have hb : AnalyticAt ℂ (fun z => P.f (P.a/z)) W := (P.hol _ hz).comp ha
  exact analyticAt_const.fun_div hb he

theorem estimate (ht : Tendsto (fun z => P.a / z - P.a / full z) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    ∃ R ≥ P.cut, ∃ M ≥ (0:ℝ), ∀ W : ℂ, R < W.re →
      ‖step P W - W - 1‖ ≤ M * W.re ^ (-(1:ℝ)) := by
  obtain ⟨h,hh,h0,he⟩ := inverse_error P ht
  obtain ⟨L,hL,V,hV,hl⟩ := RayKernel.local_lipschitz hh
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp he).and (show ∀ᶠ z in 𝓝 0, z ∈ V from hV))
  refine ⟨max P.cut (‖P.a‖/r),le_max_left _ _,L*‖P.a‖,by positivity,?_⟩
  intro W hW
  obtain ⟨ht',hs⟩ := max_lt_iff.mp hW
  have hw := P.cut_pos.trans ht'
  have hn := hw.trans_le (re_le_norm W)
  have hb : ‖P.a/W‖ < r := by
    rw [norm_div,div_lt_iff₀ hn,mul_comm]
    exact (div_lt_iff₀ hr).mp (hs.trans_le (re_le_norm W))
  obtain ⟨he',hv⟩ := h (mem_ball_zero_iff.mpr hb)
  have hs' := he' (div_ne_zero P.ne (norm_pos_iff.mp hn))
  rw [inv_inv] at hs'
  unfold step
  rw [hs',← h0,Real.rpow_neg_one,mul_assoc,← div_eq_mul_inv]
  refine (hl _ (mem_of_mem_nhds hV) _ hv).trans ?_
  rw [sub_zero,norm_div]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (norm_nonneg _) hw (re_le_norm W)) hL

end LeanLibrary.RepellingClock
