module

public import LeanLibrary.ComplexDynamics.MirrorLine.Residue

/-! MirrorLine — Symmetry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MirrorLine

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

def mirror (z : ℂ) := conj (z+kappa)
def move (n : ℕ) (z : ℂ) := conj (z+CuspMirror.cost (angle n z))

theorem move_limit (z : ℂ) :
    Tendsto (fun n => move n z) atTop (𝓝 (mirror z)) := by
  have hh := cost_analytic.continuousAt.tendsto.comp (angle_zero z)
  rw [cost_at_zero] at hh
  exact (hh.const_add z).star

theorem move_identity (t : ℂ) : ∀ᶠ n : ℕ in atTop,
    param (angle n (move n t)) = conj (param (angle n t)) := by
  filter_upwards [(angle_zero t).eventually reflection,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖t‖)] with n hn hm
  let a := angle n t
  have ha : a ≠ 0 := by
    apply inv_ne_zero
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re]
    linarith [re_le_norm t]
  obtain ⟨_,he⟩ := flip_sum ha hn.2.1
  have hh : (n:ℂ)-conj (t+CuspMirror.cost a) = (reflected a)⁻¹ := by
    rw [reflected,inv_neg,← map_inv₀,← map_natCast (conj : ℂ →+* ℂ) n,
      ← map_sub,← map_neg]
    congr 1
    rw [← he,show a⁻¹ = (n:ℂ)-t from inv_inv _]
    ring
  rw [move,angle,hh,inv_inv]
  exact hn.1

def target (z : ℂ) : ℂ := 1/2+27/16*z

theorem orbit_picture (n : ℕ) (z : ℂ) :
    (quadraticMap (param (angle n z)))^[n+1] 0 =
      turn (angle n z)*target (picture n z) := by
  rw [iterate_succ_apply,show quadraticMap (param (angle n z)) 0 = param (angle n z) by
    simp [quadraticMap],← start_shot,start,reciprocal,quadratic_coeff,div_neg,neg_div,neg_neg,
    div_inv_eq_mul,target,picture]
  ring

theorem clock_convergence (hl : (L : Filter ℕ) ≤ atTop) :
    TendstoLocallyUniformly picture (clock L 0) (L : Filter ℕ) := by
  have h := profile_uniform (d := id) (L := L) (tendsto_id.mono_left hl)
  simpa only [show clock L 0 = profile L id by ext z; simp [clock];rfl,id_eq] using h

theorem orbit_limit (hl : (L : Filter ℕ) ≤ atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) :
    Tendsto (fun n => (quadraticMap (param (angle n (U n))))^[n+1] 0)
      (L : Filter ℕ) (𝓝 (target (clock L 0 z))) := by
  have ha : Tendsto (fun n => angle n (U n)) (L : Filter ℕ) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [(PhaseTargets.angle_small (‖z‖+1) hr).filter_mono hl,
      hu.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn hh
    exact (hn _ (mem_closedBall_zero_iff.mpr hh.le)).1
  have ht := turn_jet.2.2.continuousAt.tendsto.comp ha
  have hp := (clock_convergence hl).tendsto_comp (clock_entire hl 0).continuous.continuousAt hu
  have h := ht.mul (tendsto_const_nhds (x := (1:ℂ)/2) |>.add (hp.const_mul (27/16)))
  rw [turn_jet.2.1,one_mul] at h
  exact h.congr (fun n => (orbit_picture n _).symm)

theorem symmetry (hl : (L : Filter ℕ) ≤ atTop) (z : ℂ) :
    clock L 0 (mirror z) = conj (clock L 0 z) := by
  have hh : target (clock L 0 (mirror z)) = conj (target (clock L 0 z)) := by
    apply tendsto_nhds_unique (orbit_limit hl ((move_limit z).mono_left hl))
    apply (orbit_limit hl (tendsto_const_nhds (x := z))).star.congr'
    filter_upwards [(move_identity z).filter_mono hl] with n hn
    rw [hn,conjugate_orbit];rfl
  simp only [target,map_add,map_mul,map_div₀,map_one,map_ofNat] at hh
  linear_combination 16/27 * hh

end LeanLibrary.MirrorLine
