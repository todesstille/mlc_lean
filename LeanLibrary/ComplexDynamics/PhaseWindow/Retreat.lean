module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Backward

/-! PhaseWindow — Retreat. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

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
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

theorem late (hk : IsCompact K) (hi : K ⊆ X) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {f S g}, Branch f S g → ∀ u ∈ K,
      ‖RepellingFatou.time f (g^[n] u) - (n:ℂ)‖ < (n:ℝ)*ε := by
  obtain ⟨B,hB,h⟩ := inverse_orbit hk hi
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.def (show 0 < ε/10^8 by positivity)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((B+ε)*2/ε))] with n hn hm
  rw [div_lt_iff₀ hε] at hm
  rw [id,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by simp)),
    abs_of_pos (by positivity)] at hn
  intro f S g hg u hu
  exact lt_of_le_of_lt (h hg u hu n) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Pull back on the two-sheeted domain using the analytic square
root of the inverse rotation at each step. -/
def retreat (a u : ℂ) := turn (-a/2) * stepQ u

theorem squared_turn (a : ℂ) : turn a * (turn (-a/2))^2 = 1 := by
  unfold turn
  rw [pow_two,← Complex.exp_add,← Complex.exp_add,show kappa*a+
    (kappa*(-a/2)+kappa*(-a/2)) = 0 by ring,Complex.exp_zero]

theorem retreat_step (a : ℂ) (hu : u ∈ X) :
    twist Qzero (turn a) (retreat a u ^ 2) = u^2 := by
  rw [twist,retreat,mul_pow,← mul_assoc,squared_turn,one_mul,stepQ_projects hu]

theorem initial_retreat : retreat 0 = stepQ := by
  ext1 u
  simp [retreat,turn_jet.2.1]

def chain (n : ℕ) (p : ℂ × ℂ) := (retreat p.2)^[n] p.1

theorem initial_chain (u : ℂ) (n : ℕ) : chain n (u,0) = stepQ^[n] u := by
  simp [chain,initial_retreat]

theorem analytic_chain (hu : u ∈ X) (n : ℕ) : AnalyticAt ℂ (chain n) (u,0) := by
  induction n with
  | zero => exact analyticAt_fst
  | succ n ih =>
    have hh := stepQ_analytic _ (show chain n (u,0) ∈ X by
      rw [initial_chain];exact stepQ_maps.iterate n hu)
    rw [show chain (n+1) = fun p => turn (-p.2/2)*stepQ (chain n p) by
      ext1 p;rw [chain,iterate_succ_apply'];rfl]
    have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => turn (-p.2/2)) (u,0) := by
      exact (analyticAt_const.fun_mul (analyticAt_snd.neg.fun_div analyticAt_const
        (by norm_num))).cexp'
    exact ht.fun_mul (hh.comp ih)

end LeanLibrary.PhaseWindow
