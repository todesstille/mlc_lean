module

public import LeanLibrary.ComplexDynamics.JointTransit.Domains

/-! JointTransit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JointTransit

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

open LeanLibrary.CuspInterior

theorem physical_regular (k n : ℕ) (ht : ‖t‖ < (n:ℝ)) :
    DifferentiableAt ℂ (physical k n) t := by
  have hn : (n:ℂ)-t ≠ 0 :=
    sub_ne_zero.mpr fun he => by rw [← he,norm_natCast] at ht;exact lt_irrefl _ ht
  have hp : DifferentiableAt ℂ (plane n) t := by
    unfold plane param CardioidPortrait.cardioidParam turn angle
    fun_prop (disch := assumption)
  have he (j : ℕ) : DifferentiableAt ℂ (fun z => (quadraticMap (plane n z))^[j] 0) t := by
    induction j with
    | zero => exact differentiableAt_const _
    | succ j ih =>
      simp only [iterate_succ_apply',quadraticMap]
      exact (ih.pow 2).add hp
  exact he _

theorem regular (ho : IsOpen (domain k)) : AnalyticOnNhd ℂ (visit k) (domain k) := by
  intro t ht
  let V := domain k ∩ ball 0 (‖t‖+1)
  have hV : IsOpen V := ho.inter isOpen_ball
  have hi : t ∈ V := ⟨ht,mem_ball_zero_iff.mpr (lt_add_one _)⟩
  have hh : ∀ᶠ n in atTop, DifferentiableOn ℂ (physical k n) V := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (‖t‖+1))] with n hn
    intro z hz
    exact (physical_regular k n ((mem_ball_zero_iff.mp hz.2).trans hn)).differentiableWithinAt
  exact (((uniform k).mono inter_subset_left).differentiableOn hh hV).analyticOnNhd hV t hi

theorem open_domain (k : ℕ) : IsOpen (domain k) := by
  induction k with
  | zero => simp [domain]
  | succ k ih =>
    rw [successor]
    refine isOpen_iff_mem_nhds.mpr fun t ht => inter_mem (ih.mem_nhds ht.1) ?_
    exact (regular ih t ht.1).continuousAt.preimage_mem_nhds (basin_open.mem_nhds ht.2)

theorem holomorphic (k : ℕ) : AnalyticOnNhd ℂ (visit k) (domain k) :=
  regular (open_domain k)

end LeanLibrary.JointTransit
