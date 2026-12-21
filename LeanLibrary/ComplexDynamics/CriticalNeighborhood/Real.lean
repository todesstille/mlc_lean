module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains

theorem quad_re {v : ℂ} (hv : ‖v‖ ≤ 1/4) : 1 + v ≠ 0 ∧ 1 ≤ ((27/8:ℂ)/(1+v)).re := by
  -- BEGIN PROOF
  have hb := norm_sub_norm_le (1 : ℂ) (-v)
  rw [norm_one, norm_neg, sub_neg_eq_add] at hb
  have hlo : (3/4 : ℝ) ≤ ‖1+v‖ := by linarith
  have hp : 0 < ‖1+v‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have he : (27/8 : ℂ) - (27/8 : ℂ)/(1+v) = (27/8 : ℂ)*v/(1+v) := by
    field_simp [hn]
    ring
  have hnorm : ‖(27/8 : ℂ) - (27/8 : ℂ)/(1+v)‖ ≤ 9/8 := by
    rw [he, norm_div, norm_mul, norm_div]
    norm_num
    apply (div_le_iff₀ hp).mpr
    linarith
  have hreal := (Complex.re_le_norm ((27/8 : ℂ) - (27/8 : ℂ)/(1+v))).trans hnorm
  have hc : ((27/8 : ℂ)).re = 27/8 := by norm_num [Complex.div_re]
  rw [Complex.sub_re, hc] at hreal
  exact ⟨hn, by linarith⟩
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
