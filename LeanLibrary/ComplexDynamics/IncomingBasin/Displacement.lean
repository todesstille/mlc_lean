module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Cauchy

/-! IncomingBasin — Displacement. -/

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

theorem reaches (hw : w ∈ basin) : ∀ᶠ n in atTop, 1 < (recPos w n).re := by
  obtain ⟨k,hk⟩ := hw
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh := march hk (n-k)
  rw [Nat.sub_add_cancel hn] at hh
  linarith [Nat.cast_nonneg (α := ℝ) (n-k)]

theorem goes_right (hw : w ∈ basin) : Tendsto (fun n => (recPos w n).re) atTop atTop := by
  obtain ⟨k,hk⟩ := hw
  rw [← tendsto_add_atTop_iff_nat k]
  exact tendsto_atTop_mono (march hk) (tendsto_atTop_add_const_left _ _
    tendsto_natCast_atTop_atTop)

theorem tends_zero (hw : w ∈ basin) : Tendsto (centered w) atTop (𝓝 0) := by
  have ht := tendsto_atTop_mono (fun n => re_le_norm (recPos w n)) (goes_right hw)
  have he := tendsto_inv_atTop_zero.comp ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [comp_def,recPos,norm_inv] using he

theorem gap_identity (hh : 1 < (recPos w n).re) :
    displacement w n = gap w n * (1+gap w n * centered w n) := by
  have hx := nonzero hh
  have hy := ofReal_ne_zero.mpr (entry_estimate n).2.ne
  rw [gap,recPos,recPos,critical]
  rw [displacement,← centered]
  field_simp
  ring

theorem available (hw : w ∈ basin) : ∃! s, incoming w s := by
  obtain ⟨s,hs⟩ := exists_gap hw
  have hh := hs.mul ((hs.mul (tends_zero hw)).const_add 1)
  rw [mul_zero,add_zero,mul_one] at hh
  have hd : incoming w s := hh.congr' ((reaches hw).mono fun _ he => (gap_identity he).symm)
  exact ⟨s,hd,fun _ he => tendsto_nhds_unique he hd⟩

end LeanLibrary.IncomingBasin
