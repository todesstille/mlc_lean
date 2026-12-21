module

public import LeanLibrary.ComplexDynamics.LiftSeam.Setup

/-! Holomorphic variation along arbitrary complex parameter disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointFactor
open LeanLibrary.FixedPointSplitting LeanLibrary.MovingFixedPoint
variable {H : ℂ → ℂ → ℂ} {A y : ℂ → ℂ} {U : Set ℂ} {p : ℂ}

/-- Both the angle and the base map may vary. -/
structure Motion (H : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (U : Set ℂ) (D ε : ℝ) : Prop where
  domain : IsOpen U
  angle : AnalyticOnNhd ℂ A U
  joint : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2))
  setup : ∀ p ∈ U, Setup (H p) (A p) D ε

theorem Motion.varies (m : Motion H A U D ε) : Varies H (turn ∘ A) U :=
  ⟨m.domain,fun _ hp => (m.setup _ hp).input.base,
    fun _ hp => (turn_jet.1 _ (mem_univ _)).comp (m.angle _ hp),
    fun _ hp => (m.setup _ hp).input.window_mem,m.joint⟩

theorem Motion.fixed (m : Motion H A U D ε) (hp : p ∈ U) :
    AnalyticAt ℂ (fun q => fixedPt (H q) (A q)) p :=
  point_analytic m.varies _ hp

theorem Motion.project (m : Motion H A U D ε) (hp : p ∈ U)
    (hy : AnalyticAt ℂ y p) (hw : y p ∈ regularSet (A p)) :
    AnalyticAt ℂ (fun q => tau (A q) (fixedPt (H q) (A q)) (y q)) p := by
  have he : AnalyticAt ℂ (fun q => CylinderProjection.factor (A q) (y q)) p :=
    (((analyticAt_const (v := -kappa)).fun_mul (m.angle _ hp)).fun_mul hy).cexp
  exact (m.fixed hp).div (analyticAt_const.sub he) (sub_ne_zero.mpr (Ne.symm hw))

theorem Motion.cofactor_along (m : Motion H A U D ε) (hp : p ∈ U)
    (hy : AnalyticAt ℂ y p) (hw : y p ∈ localDisk) (hn : y p ∈ punctures (fixedPt (H p) (A p))) :
    AnalyticAt ℂ (fun q => cofactor (H q) (turn (A q)) (y q)) p := by
  have hu := scaled_local (m.setup p hp).input.window_mem hw
  have hs : turn (A p)*y p ∈ ball (0:ℂ) (1/2) :=
    ball_subset_ball (by norm_num [radius] : radius ≤ 1/2) hu
  have ht : AnalyticAt ℂ (fun q => twist (H q) (turn (A q)) (y q)) p :=
    (m.joint _ ⟨hp,hs⟩).comp (analyticAt_id.prod ((m.varies.parameter p hp).fun_mul hy))
  have hd := hy.fun_mul (hy.fun_sub (m.fixed hp))
  have hne := mul_ne_zero hn.1 (sub_ne_zero.mpr hn.2)
  refine ((ht.fun_sub hy).fun_div hd hne).congr ?_
  filter_upwards [m.domain.mem_nhds hp,hd.continuousAt.eventually_ne hne] with q hq hq'
  have hi := (m.setup q hq).input
  rw [(factor_data hi.base hi.window_mem).identity,add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ hq'

theorem Motion.lift_along (m : Motion H A U D ε) (hp : p ∈ U)
    (hy : AnalyticAt ℂ y p) (hw : y p ∈ theta (A p) D) :
    AnalyticAt ℂ (fun q => liftMap (H q) (A q) (y q)) p := by
  have hi := m.setup _ hp
  obtain ⟨hr,hd⟩ := hi.valid hw
  have hz := m.project hp hy hr
  have hn := tau_maps hi.distinct hr
  have hc := m.cofactor_along hp hz hd hn
  have hq : AnalyticAt ℂ
      (fun q => quotient (H q) (A q) (tau (A q) (fixedPt (H q) (A q)) (y q))) p :=
    analyticAt_const.sub (((m.fixed hp).mul hc).div
      (analyticAt_const.add (hz.mul hc)) (denom hi.input hd).2)
  have hl : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd (fun _ hx => (Complex.differentiableAt_log hx).differentiableWithinAt)
      Complex.isOpen_slitPlane
  exact hy.add (((hl _ (quotient_control hi.input hd).2.2.1).comp (x := p) (f :=
    fun q => quotient (H q) (A q) (tau (A q) (fixedPt (H q) (A q)) (y q))) hq).div
    (analyticAt_const.mul (m.angle _ hp)) (mul_ne_zero kappa_size.2.2 hi.input.nonzero))

theorem Motion.error_family (m : Motion H A U D ε) (hs : ∀ q ∈ U, Spaced (A q) D R)
    (he : 0 ≤ ε) (hc : cost*ε ≤ ρ) (hr : ρ ≤ 1/32) :
    SmallFamily (fun p => error (liftMap (H p) (A p))) (fun _ => R) U ε ρ := by
  refine ⟨fun p hp => (hs _ hp).small (m.setup p hp).uniform he hc hr,
    fun _ _ => analyticAt_const,?_⟩
  intro p hp z hz y hy hw
  have ht := (hs p hp).buffer (seam_strip hz).1 hw hr
    (mem_closedBall_self (div_nonneg (weight_pos _).le (by norm_num)))
  exact (m.lift_along hp hy ht).sub (hy.add analyticAt_const)

theorem Motion.variation (m : Motion H A U D ε) (hs : ∀ q ∈ U, Spaced (A q) D R)
    (he : 0 ≤ ε) (hc : cost*ε ≤ ρ) (hr : ρ ≤ 1/32) (hz : z ∈ strip) :
    AnalyticOnNhd ℂ (fun p => solution (liftMap (H p) (A p)) R z) U ∧
    AnalyticOnNhd ℂ (fun p => plane (H p) (A p) R z) U := by
  have hu := (m.error_family hs he hc hr).inverseAbel_analytic m.domain hz
  refine ⟨hu,fun p hp => m.project hp (hu _ hp) ?_⟩
  have hi := m.setup p hp
  exact hi.lift.inputs ((hs p hp).lands ((hs p hp).fundamental hi.uniform he hc hr) hr hz)

end LeanLibrary.LiftSeam
