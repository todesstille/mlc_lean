module

public import LeanLibrary.ComplexDynamics.TransitArcs.Period

/-! TransitArcs — Center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitArcs

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem critical_link (a : ℂ) (N : ℕ) :
    (quadraticMap (param a))^[N+1] 0 =
      LiftedFamily.affine a (orbit Qzero a N) := by
  rw [iterate_succ_apply,quadraticMap,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  have he := (affine_conjugacy a).iterate_right N criticalValue
  rw [affine_critical] at he
  exact he.symm

theorem short_iff (p : ℕ) (a : ℂ)
    (hp : IsPeriodicPt (quadraticMap (param a)) p 0) :
    IsPeriodicPt (twist Qzero (turn a)) p criticalValue := by
  have he := (affine_conjugacy a).iterate_right p criticalValue
  rw [affine_critical] at he
  have hh : (quadraticMap (param a))^[p] (param a) = param a := by
    simpa only [quadraticMap,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
      using (show (quadraticMap (param a))^[p] (quadraticMap (param a) 0) =
        quadraticMap (param a) 0 from hp.apply)
  rw [hh,← affine_critical a] at he
  unfold LiftedFamily.affine at he
  exact mul_left_cancel₀ (scale_ne a) (add_right_cancel he)

theorem exact_period (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
    turn (angle N t) * orbit Qzero (angle N t) N = -8/27 →
      minimalPeriod (quadraticMap (param (angle N t))) 0 = N+1 := by
  filter_upwards [no_short_return B] with N hn
  intro t ht he
  let a := angle N t
  have hp : IsPeriodicPt (quadraticMap (param a)) (N+1) 0 := by
    change (quadraticMap (param a))^[N+1] 0 = 0
    rw [critical_link,LiftedFamily.affine,LiftedFamily.scale,
      show 27/16 * (turn a)^2 * orbit Qzero a N =
        27/16*turn a*(turn a*orbit Qzero a N) by ring,show turn a * orbit Qzero a N = -8/27 from he]
    ring
  apply (Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero N)
    hp.minimalPeriod_dvd _).symm
  exact lt_of_not_ge (fun h => hn t ht Qzero (Or.inl rfl) _
    (hp.minimalPeriod_pos (Nat.succ_pos _)) h (short_iff _ _ (isPeriodicPt_minimalPeriod _ _)))

end LeanLibrary.TransitArcs
