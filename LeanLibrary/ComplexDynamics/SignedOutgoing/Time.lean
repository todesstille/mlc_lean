module

public import LeanLibrary.ComplexDynamics.OutgoingStripDisk.Result

/-! Both input sectors in the outgoing reciprocal disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOutgoing

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

open LeanLibrary.OutgoingStripDisk
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SignedOrbit
open LeanLibrary.FamilyReturn LeanLibrary.CoherentPanel LeanLibrary.ExteriorCylinder
open LeanLibrary.SignedFatouSheet LeanLibrary.LiftSeam LeanLibrary.SheetVertex
open scoped ComplexConjugate
variable {d : Profile} {μ δ : ℝ} {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}

theorem mirror_slope (hf : f ∈ baseClass) : slopeMap (mirror f) = mirror (slopeMap f) := by
  funext z
  have hh := base_data hf
  have hm := base_data (mirror_base hf)
  by_cases hz : z = 0
  · rw [hz,(slope_analytic hm).2,mirror,map_zero,(slope_analytic hh).2,map_one]
  apply mul_left_cancel₀ hz
  rw [slope_product hm,mirror,mirror,← slope_product hh,map_mul,starRingEnd_self_apply]

theorem mirror_time (hf : f ∈ baseClass) (z : ℂ) :
    reciprocal (mirror f) (conj z) = conj (reciprocal f z) := by
  have hd := reflected_derivative
    ((slope_analytic (base_data hf)).1 _ (mem_ball_self (by norm_num))).differentiableAt.hasDerivAt
  rw [map_zero,← mirror_slope hf] at hd
  rw [reciprocal,reciprocal,coeff,coeff,hd.deriv,map_neg,map_inv₀,map_mul]

def phase (m : ℕ) (a : ℂ) :=
  if 0 < a.re then (m:ℂ)-a⁻¹ else (m:ℂ)+a⁻¹

def Entry (f U : ℂ → ℂ) (a z : ℂ) (C : ℝ) (m j : ℕ) :=
  ∃ w ∈ ball (center m) (8*(j:ℝ)), 1 < w.re ∧ w.re < |a⁻¹.re|-C+1 ∧ U w = z ∧
    ‖w-center m‖ ≤ 8*(‖reciprocal f z-phase m a‖+(j:ℝ)/100)

end LeanLibrary.SignedOutgoing
