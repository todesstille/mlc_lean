module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Price

/-! IncomingBasin — Cauchy. -/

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

theorem envelope_bound (h : 1 < (recPos w k).re) (hn : 4 ≤ n) :
    ‖gap w (n+k)‖ ≤ 2*‖gap w (4+k)‖*(1-2/(n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num;linarith
  | succ n hn ih =>
    have hh : 4 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu : ‖gap w (n+k)‖ ≤ 2*‖gap w (4+k)‖ :=
      ih.trans (mul_le_of_le_one_right (by positivity) (by linarith [show 0 ≤ 2/(n:ℝ) by positivity]))
    rw [Nat.succ_add,Nat.cast_succ]
    have hm := (gap_step h (show 0 < n by omega)).trans
      (div_le_div_of_nonneg_right hu (sq_nonneg _))
    rw [div_eq_mul_one_div (2*‖gap w (4+k)‖)] at hm
    have hg := hm.trans (mul_le_mul_of_nonneg_left (real_price hh) (by positivity))
    linarith [norm_le_norm_sub_add (gap w (n+k+1)) (gap w (n+k))]

theorem gap_tail (h : 1 < (recPos w k).re) (hn : 4 ≤ n) (hm : n ≤ m) :
    ‖gap w (m+k)-gap w (n+k)‖ ≤ 2*‖gap w (4+k)‖*(2/(n:ℝ)-2/(m:ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hh : 4 ≤ (m:ℝ) := by exact_mod_cast hn.trans hm
    have hu : ‖gap w (m+k)‖ ≤ 2*‖gap w (4+k)‖ :=
      (envelope_bound h (hn.trans hm)).trans
        (mul_le_of_le_one_right (by positivity) (by linarith [show 0 ≤ 2/(m:ℝ) by positivity]))
    rw [Nat.succ_add,Nat.cast_succ]
    have he := (gap_step h (show 0 < m by omega)).trans
      (div_le_div_of_nonneg_right hu (sq_nonneg _))
    rw [div_eq_mul_one_div (2*‖gap w (4+k)‖)] at he
    have hg := he.trans (mul_le_mul_of_nonneg_left (real_price hh) (by positivity))
    linarith [norm_sub_le_norm_sub_add_norm_sub (gap w (m+k+1)) (gap w (m+k)) (gap w (n+k))]

theorem exists_gap (hw : w ∈ basin) : ∃ s, Tendsto (gap w) atTop (𝓝 s) := by
  obtain ⟨k,hk⟩ := hw
  have hc : CauchySeq (fun n => gap w (n+k)) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    have ht : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := ht.const_mul (2*‖gap w (4+k)‖)
    rw [mul_zero] at h
    obtain ⟨N,hN,he⟩ := ((eventually_ge_atTop 4).and (h.eventually (gt_mem_nhds hε))).exists
    refine ⟨N,?_⟩
    intro m hm
    rw [dist_eq_norm]
    exact (gap_tail hk hN hm).trans_lt ((mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by positivity)).trans_lt he)
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨s,(tendsto_add_atTop_iff_nat k).mp hs⟩

end LeanLibrary.IncomingBasin
