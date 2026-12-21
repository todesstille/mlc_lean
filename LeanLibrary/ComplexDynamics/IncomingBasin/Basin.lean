module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Displacement

/-! IncomingBasin — Basin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.IncomingBasin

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

open LeanLibrary.BasinTransit

theorem basin_iff :
    w ∈ basin ↔ Tendsto (centered w) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, centered w n ≠ 0 := by
  refine ⟨fun h => ⟨tends_zero h,(reaches h).mono fun _ he => nonzero he⟩,?_⟩
  rintro ⟨ht,hh⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (Metric.tendsto_nhds.mp ht (1/4) (by norm_num)))
  have hs (n : ℕ) (hn : N ≤ n) : (recPos w n).re + 1/2 ≤ (recPos w (n+1)).re := by
    have hg := (hN n hn).2
    rw [dist_zero_right] at hg
    have hu : 4 < ‖recPos w n‖ := by
      rw [recPos,norm_neg,norm_inv,lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr (hN n hn).1)]
      simpa using hg
    have he : 2 < ‖recPos w n-1‖ := by
      have hf := norm_le_norm_sub_add (recPos w n) 1
      rw [norm_one] at hf
      linarith
    have hd := norm_inv (recPos w n-1)
    have hl := abs_re_le_norm (recPos w n-1)⁻¹
    rw [hd] at hl
    have hb := (abs_le.mp hl).1
    rw [rec_step (hN n hn).1 (hN (n+1) (by omega)).1,add_re,add_re,one_re]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) he.le,
      one_div ‖recPos w n-1‖]
  have h (m : ℕ) : (recPos w N).re + m/2 ≤ (recPos w (m+N)).re := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add,Nat.cast_succ]
      linarith [hs (m+N) (by omega)]
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(1-(recPos w N).re))
  exact ⟨m+N,by linarith [h m]⟩

theorem incoming_iff : (∃ s, incoming w s) ↔ w ∈ basin := by
  refine ⟨?_,fun hw => (available hw).exists⟩
  rintro ⟨s,hs⟩
  have he := continuous_ofReal.continuousAt.tendsto.comp entry_zero
  rw [ofReal_zero] at he
  have hh := (he.mul (show Tendsto (displacement w) atTop (𝓝 s) from hs)).const_add 1
  rw [zero_mul,add_zero] at hh
  have hx (n : ℕ) :
      centered w n = (RealPassage.entry n:ℂ)*(1+(RealPassage.entry n:ℂ)*displacement w n) := by
    have hn := ofReal_ne_zero.mpr (entry_estimate n).2.ne
    rw [displacement,← centered]
    field_simp
    ring
  refine basin_iff.mpr ⟨?_,?_⟩
  · have hg := he.mul hh
    rw [zero_mul] at hg
    exact hg.congr fun n => (hx n).symm
  filter_upwards [hh.eventually_ne one_ne_zero] with n hn
  rw [hx]
  exact mul_ne_zero (ofReal_ne_zero.mpr (entry_estimate n).2.ne) hn

end LeanLibrary.IncomingBasin
