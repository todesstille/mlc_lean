module

public import LeanLibrary.ComplexDynamics.DividingGerm.Landing

/-! DividingGerm — Coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DividingGerm

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RotationTree LeanLibrary.BoundaryExtension LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter LeanLibrary.NeutralCycles
open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition LeanLibrary.NearParabolicFamily
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.LiftedFamily
open LeanLibrary.TwoWakeSides LeanLibrary.WakeBoundary LeanLibrary.MarkedWake
variable {G P : ℂ → ℂ} {ρ : ℝ} {a : ℂ}
open LeanLibrary.ComponentIntersections

/-- Equality on the upper closed half-disc gives a two-sided germ at every
point of its real diameter. -/
theorem real_germ {F : ℂ → ℂ} (ha : a ∈ upper ρ)
    (hf : AnalyticAt ℂ F a) (hg : AnalyticAt ℂ G a) (he : EqOn F G (upper ρ)) :
    F =ᶠ[𝓝 a] G := by
  let f := fun t : ℝ => a + (t : ℂ)
  have ht : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    have hc : Continuous f := continuous_const.add continuous_ofReal
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [Filter.EventuallyEq,← hf.frequently_eq_iff_eventually_eq hg,frequently_nhdsWithin_iff]
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds ha.1),self_mem_nhdsWithin] with t hb hn
  have hh : 0 ≤ a.im := ha.2
  exact ⟨he ⟨hb,by simp [f,hh]⟩,by simpa [f] using (show t ≠ 0 from hn)⟩

theorem attached (h : SatelliteChain p H θ r) (hn : Node (p i) (H i) ρ P)
    (ha : (θ i:ℂ) ∈ ball 0 ρ) :
    ∃ b G, Extends (p i) b G ∧ G (rotation (θ i)) = r i ∧
      (param ∘ P) =ᶠ[𝓝 (θ i:ℂ)] G ∘ turn := by
  obtain ⟨a,G,he,hg,hh⟩ := hn.physical
  have hs := h.attaches i
  rw [he] at hs
  obtain ⟨_,_,_,_,h₁,h₂⟩ := aligned hn.period hg (h.large i) hs
  have hu : (θ i:ℂ) ∈ upper ρ := ⟨ha,by simp⟩
  refine ⟨a,G,hg,h₂.symm.trans h₁,?_⟩
  exact real_germ hu ((param_analytic _).comp (hn.analytic _ ha))
    ((hg.analytic _ (closed_upper hu.2)).comp (turn_jet.1 _ (mem_univ _))) hh

def coordinate (S : ∀ i, LevelSector p H θ r i) (i : ℕ) (c : ℂ) :=
  log (levelMultiplier S i c)/kappa

theorem kappa_pos : 0 < ‖kappa‖ := by simp [kappa,Real.pi_pos]

theorem kappa_length : ‖kappa‖ = 2*Real.pi := by
  simp [kappa,abs_of_pos Real.pi_pos]

theorem coordinate_root (S : ∀ i, LevelSector p H θ r i) (i : ℕ)
    (ht : ‖turnLog (θ i)‖ ≤ 1) :
    coordinate S i (r i) = (θ i:ℂ) := by
  have he : levelMultiplier S i (r i) = exp (turnLog (θ i)) := (S i).data.angle
  rw [coordinate,he,small_log ht]
  exact mul_div_cancel_left₀ _ (norm_pos_iff.mp kappa_pos)

theorem coordinate_turn (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) :
    turn ∘ coordinate S i =ᶠ[𝓝 z] levelMultiplier S i := by
  filter_upwards [(analytic_multiplier h hij _ hz).continuousAt.eventually
    (eventually_ne_nhds (multiplier_ne h hij hz))] with c hc
  change exp (kappa * (log (levelMultiplier S i c)/kappa)) = _
  rw [mul_div_cancel₀ _ (norm_pos_iff.mp kappa_pos),exp_log hc]

theorem coordinate_analytic (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) (hs : ‖log (levelMultiplier S i z)‖ ≤ 1) :
    AnalyticAt ℂ (coordinate S i) z := by
  have hh := (abs_im_le_norm _).trans hs
  rw [log_im] at hh
  have hm := mem_slitPlane_iff_arg.mpr
    ⟨((le_abs_self _).trans hh |>.trans_lt (by linarith [Real.pi_gt_three])).ne,
      multiplier_ne h hij hz⟩
  exact ((analytic_multiplier h hij z hz).clog hm).div_const

end LeanLibrary.DividingGerm
