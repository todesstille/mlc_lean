module

public import LeanLibrary.ComplexDynamics.CuspInterior.Cusp

/-! CuspInterior — Identification. -/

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

theorem petal (w : ℂ) (k : ℕ) :
    1 < (recPos w k).re ↔ ‖(quadraticMap (1/4))^[k] w‖ < 1/2 := by
  let z := (quadraticMap (1/4))^[k] w
  change 1 < (-(z-1/2)⁻¹).re ↔ ‖z‖ < 1/2
  by_cases hz : z-1/2 = 0
  · rw [hz,sub_eq_zero.mp hz]
    norm_num
  have he : normSq (z-1/2) = ‖z‖^2 - z.re + 1/4 := by
    rw [← normSq_eq_norm_sq,normSq_apply,normSq_apply]
    norm_num
    ring
  rw [neg_re,inv_re,← neg_div,lt_div_iff₀ (normSq_pos.mpr hz),he,sub_re]
  norm_num
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem basin_open : IsOpen basin := by
  rw [show basin = ⋃ n : ℕ, {w | ‖(quadraticMap (1/4))^[n] w‖ < 1/2} by
    ext w;simp [basin,petal]]
  exact isOpen_iUnion fun n => isOpen_lt
    (((differentiable_quadraticMap _).iterate n).continuous.norm) continuous_const

theorem stays_filled (hw : w ∈ basin) : w ∈ filled (1/4) := by
  have ht := (tends_zero hw).add_const (1/2)
  rw [zero_add] at ht
  have hu : Tendsto (fun n : ℕ => 2^n * potential (1/4) w) atTop
      (𝓝 (potential (1/4) (1/2))) := by
    refine ((continuous_potential _).continuousAt.tendsto.comp ht).congr fun n => ?_
    rw [comp_apply,centered,sub_add_cancel,quadratic_height]
  have hp : 0 ≤ potential (1/4) w := Polynomial.dynamicalGreen_nonneg (by simp) w
  refine potential_zero.mp (le_antisymm (le_of_not_gt fun hh => ?_) hp)
  exact not_tendsto_nhds_of_tendsto_atTop
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hh) _ hu

theorem interior_basin : interior (filled (1/4)) = basin := by
  refine Subset.antisymm ?_ (interior_maximal (fun w hw => stays_filled hw) basin_open)
  intro w hw
  by_contra hn
  have hh (n : ℕ) : 1/2 ≤ ‖(quadraticMap (1/4))^[n] w‖ :=
    not_lt.mp fun he => hn ⟨n,(petal w n).mpr he⟩
  apply hn
  refine basin_iff.mpr ⟨radial_limit (on_circle hw hh),Eventually.of_forall fun n he => ?_⟩
  have hi := (interior_forward (1/4)).iterate n hw
  rw [show (quadraticMap (1/4))^[n] w = 1/2 from sub_eq_zero.mp he] at hi
  exact not_inside hi

end LeanLibrary.CuspInterior
