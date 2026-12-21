module

public import LeanLibrary.ComplexDynamics.EndSlope.Rigid

/-! A translation limit on the full starting strip, with moving arguments. -/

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

variable {d : ℕ → ℂ}

def translate (W : ℂ → ℂ) (d : ℕ → ℂ) (n : ℕ) (z : ℂ) := W (z+d n) - W (d n)

theorem shift_mem (hd : ∀ n : ℕ, (d n).re = 0) (hz : z ∈ strip) (n : ℕ) :
    z + d n ∈ strip := by simpa [strip,hd] using hz

theorem limit_subsequence (hc : Fundamental h W (R:ℂ) ρ) (hr : ρ ≤ 1/32)
    (hd : ∀ n : ℕ, (d n).re = 0)
    (hp : ∀ z ∈ seam, Tendsto (fun n => W (z+d n+1)-W (z+d n)) atTop (𝓝 b)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ z ∈ strip, ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 z) →
      Tendsto (fun n => W (v n+d (σ n))-W (d (σ n))) atTop (𝓝 (b*z)) := by
  let G := translate W d
  have ha (n : ℕ) : AnalyticOnNhd ℂ (G n) strip := by
    intro z hz
    exact ((hc.analytic _ (shift_mem hd hz n)).comp (f := fun z => z+d n)
      (analyticAt_id.add analyticAt_const)).sub analyticAt_const
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ strip) (w : ℂ) (hw : w ∈ strip) :
      ‖G n z - G n w‖ ≤ 2*‖z-w‖ := by
    have hh := hc.upper (shift_mem hd hz n) (shift_mem hd hw n)
    rw [add_sub_add_right_eq_sub] at hh
    simp only [G,translate,sub_sub_sub_cancel_right]
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hb : TauCeti.IsLocallyBoundedOn G strip := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K hK hk => ?_
    obtain ⟨B,hB⟩ := hk.isBounded.exists_norm_le
    refine ⟨2*B,fun n z hz => ?_⟩
    have h := hl n z (hK hz) 0 zero_strip
    simp only [G,translate,zero_add,sub_self,sub_zero] at h ⊢
    exact h.trans (by linarith [hB z hz])
  obtain ⟨σ,g,hσ,hg,hu⟩ := TauCeti.montel strip_open (fun n => (ha n).differentiableOn) hb
  have hg' := hg.analyticOnNhd strip_open
  have h0 : g 0 = 0 := tendsto_nhds_unique (hu.tendsto_at zero_strip)
    (by simp [G,translate])
  have hL (z : ℂ) (hz : z ∈ strip) (w : ℂ) (hw : w ∈ strip) :
      ‖g z - g w‖ ≤ 2*‖z-w‖ :=
    le_of_tendsto ((hu.tendsto_at hz).sub (hu.tendsto_at hw)).norm
      (Eventually.of_forall fun _ => hl _ z hz w hw)
  have he (z : ℂ) (hz : z ∈ seam) : g (z+1) = g z + b := by
    obtain ⟨hz',hz''⟩ := seam_strip hz
    have hh := (hu.tendsto_at hz'').sub (hu.tendsto_at hz')
    have ht : g (z+1) - g z = b := by
      apply tendsto_nhds_unique hh
      simpa only [comp_def,G,translate,sub_sub_sub_cancel_right,add_right_comm z 1] using
        (hp z hz).comp hσ.tendsto_atTop
    linear_combination ht
  refine ⟨σ,hσ,fun z hz v hv => ?_⟩
  rw [← rigid hg' he hL h0 hz]
  exact hu.tendsto_comp (hg'.continuousOn z hz) hz
    (tendsto_nhdsWithin_iff.mpr ⟨hv,hv.eventually (strip_open.eventually_mem hz)⟩)

end LeanLibrary.EndSlope
