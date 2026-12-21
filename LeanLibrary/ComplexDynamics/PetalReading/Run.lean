module

public import LeanLibrary.ComplexDynamics.RootPetal.Result

/-! Convergence of the perturbed physical coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

structure Run (d : ℕ → ℕ) (p : ℕ → ℂ) (l : ℕ) (C δ : ℝ)
    (P Q : ℕ → ℂ → ℂ → ℂ) : Prop where
  large : Tendsto d atTop atTop
  central : Tendsto p atTop (𝓝 (-1))
  data : ∀ᶠ i in atTop, Data (d i) l C δ (P i) (Q i)
  member : ∀ᶠ i in atTop, p i ∈ ball (-1:ℂ) δ

variable (b : Run d p l C δ P Q)
include b

theorem Run.large_real : Tendsto (fun i => (d i:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp b.large

theorem Run.angle_zero : Tendsto (fun i => angle (d i) (p i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [b.data,b.member,b.large.eventually (LeanLibrary.PhaseTargets.angle_small 2 he)]
    with i hi hp ha
  exact (ha _ (input_angle hp hi.size (d i)).1).1

theorem Run.turn_one : Tendsto (fun i => turn (angle (d i) (p i))) atTop (𝓝 1) := by
  simpa only [turn,mul_zero,Complex.exp_zero] using
    (b.angle_zero.const_mul kappa).cexp

theorem Run.param_limit : Tendsto (fun i => plane (d i) (p i)) atTop (𝓝 (1/4)) := by
  have ht := b.turn_one
  convert (ht.div_const 2).sub ((ht.pow 2).div_const 4) using 2
  · rfl
  · ring

theorem Run.grows : Tendsto (fun i => width (d i) C (p i)+1) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  filter_upwards [b.data,b.member,b.large_real.eventually (eventually_ge_atTop (r+C))]
    with i hi hp h
  linarith [(hi.width_bound hp).1]

theorem Run.samples (hZ : Reference Qzero Z) :
    Samples Qzero univ Z (fun i => twist Qzero (turn (angle (d i) (p i))))
      (fun i => P i (p i)) (fun i => width (d i) C (p i)+1) := by
  have h := b.data.and b.member
  refine ⟨Or.inl ⟨rfl,rfl⟩,hZ,b.grows,?_,h.mono fun _ hi => (hi.1.panel hi.2).clear.analytic,
    h.mono fun _ hi => (hi.1.panel hi.2).clear.mark,
    h.mono fun _ hi w hw hw' => ((hi.1.panel hi.2).clear.abel w hw (w+1) hw').mpr rfl,?_⟩
  · intro x _
    have ht := (b.turn_one.comp (index_limit (x := x))).mul point_limit
    rw [one_mul] at ht
    have hc : Continuous Qzero := by unfold Qzero;fun_prop
    exact hc.continuousAt.tendsto.comp ht
  · have hh : (1:ℝ)/2 < ‖(1:ℂ)‖ := by norm_num
    filter_upwards [h,b.turn_one.norm.eventually (lt_mem_nhds hh)] with i hi hm w hw
    have hb := (hi.1.panel hi.2).clear.small _ hw
    rw [norm_mul] at hb
    nlinarith [norm_nonneg (P i (p i) w)]

end LeanLibrary.PetalReading
