module

public import LeanLibrary.ComplexDynamics.CuspInterior.Expansion

/-! CuspInterior — Cusp. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspInterior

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

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

theorem radius_test (z : ℂ) : ‖quadraticMap (1/4) z - 1/2‖^2 =
    2*(‖z‖^4 + 1/16) - ‖quadraticMap (1/4) z‖^2 := by
  have hh := parallelogram_law_with_norm ℂ (z^2) (1/4)
  rw [norm_pow,norm_div,norm_one] at hh
  norm_num at hh
  rw [quadraticMap,show z^2+1/4-1/2 = z^2-1/4 by ring]
  linarith

theorem radial_limit (h : Tendsto (fun n => ‖(quadraticMap (1/4))^[n] w‖)
    atTop (𝓝 (1/2))) : Tendsto (centered w) atTop (𝓝 0) := by
  have hh := ((((h.pow 4).add_const (1/16)).const_mul 2).sub
    ((h.comp (tendsto_add_atTop_nat 1)).pow 2))
  rw [show 2*((1/2:ℝ)^4+1/16)-(1/2)^2=0 by norm_num] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero,← tendsto_add_atTop_iff_nat 1]
  have hs := hh.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun n => ?_
  simp only [comp_apply,centered,iterate_succ_apply',← radius_test,Real.sqrt_sq (norm_nonneg _)]

theorem not_inside : (1/2:ℂ) ∉ interior (filled (1/4)) := by
  intro hi
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let a := r/2
  have ha : 0 < a := half_pos hr
  have hz : (1/2:ℂ)+a ∈ filled (1/4) := by
    refine h ?_
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact half_lt_self hr
  obtain ⟨n,hn⟩ := escapes (inv_pos.mpr ha)
  rw [at_cusp,start,turn_jet.2.1,ofReal_inv,div_neg,neg_div,neg_neg,div_inv_eq_mul,one_pow,one_mul,add_comm] at hn
  have hp := (filled_iter_iff _ _ n).mpr hz
  have h₀ := potential_zero.mpr hp
  have hh := height_lower (c := (1/4:ℂ)) hn.le
    (by rw [show ‖(1/4:ℂ)‖ = 1/4 by norm_num]; nlinarith)
  rw [h₀] at hh
  exact not_lt.mpr hh (Real.log_pos (by linarith))

end LeanLibrary.CuspInterior
