module

public import LeanLibrary.ComplexDynamics.SeamTime.Clearance

/-! Uniform control of the corrected time of the incoming seam. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamTime

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {b : ℂ} {F W : ℂ → ℂ}

theorem Safe.time_deriv (hs : Safe a w) (b : ℂ) :
    HasDerivAt (time b a) (1-drift b a w) w := by
  have he := (Complex.hasDerivAt_log (hs.left.disk (mem_closedBall_self (by norm_num))))
  have hu := (Complex.hasDerivAt_log (hs.right.disk (mem_closedBall_self (by norm_num))))
  have hd := (hasDerivAt_id' w).sub (((he.add (hu.comp w ((hasDerivAt_id' w).const_sub a⁻¹))).sub_const (Complex.log a⁻¹)).const_mul b)
  convert hd using 1
  · rfl
  unfold drift
  rw [show w-a⁻¹ = -(a⁻¹-w) by ring,div_neg]
  ring

def defect (b a : ℂ) (W : ℂ → ℂ) (z : ℂ) := time b a (W z) - z

theorem Incoming.defect_deriv (m : Incoming a R ρ F W) (hb : ‖b‖ ≤ 10^12) (hz : z ∈ strip) :
    DifferentiableAt ℂ (defect b a W) z ∧ ‖deriv (defect b a W) z‖ ≤ 5 := by
  have hs := (m.safe hz).1
  have ht := (((Safe.time_deriv hs b).comp z
    (m.chart.analytic _ hz).differentiableAt.hasDerivAt).sub (hasDerivAt_id' z))
  have hl := drift_bound hb hs.dist_zero hs.dist_next
  have hr : ‖deriv W z‖ ≤ 2 := by
    linarith [m.chart.tangent z hz,m.slope,norm_sub_norm_le (deriv W z) 1,norm_one (α := ℂ)]
  refine ⟨ht.differentiableAt,?_⟩
  have he : deriv (defect b a W) z = (1-drift b a (W z))*deriv W z - 1 := ht.deriv
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_one]
  have hu := norm_sub_le (1:ℂ) (drift b a (W z))
  rw [norm_one] at hu
  nlinarith [norm_nonneg (deriv W z)]

theorem Incoming.jump (m : Incoming a R ρ (liftMap h a) W)
    (hi : Input h a) (hu : precision*‖a‖ ≤ 1) (he : ∀ z ∈ strip, ‖error (liftMap h a) (W z)‖ ≤ 1/4)
    (t : ℝ) :
    ‖defect (coefficient h a) a W (vertical 1 t) -
      defect (coefficient h a) a W (vertical 0 t)‖ ≤
      timeBound*72*(‖a‖+1/(1+t^2)) := by
  have hs : vertical 0 t ∈ seam := by simp [seam]
  have hz := (seam_strip hs).1
  obtain ⟨hc,hl,hr,hl',hr'⟩ := (m.safe hz).1
  have hb := time_step hi hc hu hl hr hl' hr' (he _ hz)
  have ht := m.rate hz
  rw [vertical_im] at ht
  rw [show vertical 1 t = vertical 0 t+1 by simp [vertical,add_comm],defect,defect,
    m.chart.conjugates _ hs,show ∀ x y v : ℂ, x-(v+1)-(y-v) = x-y-1 by intros; ring,mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left ht (by norm_num [timeBound]))

def deviation (M : ℝ) : ℝ := 30 + timeBound*72*(M+Real.pi)

theorem Incoming.compare (m : Incoming a R ρ (liftMap h a) W)
    (hi : Input h a) (hu : precision*‖a‖ ≤ 1) (he : ∀ z ∈ strip, ‖error (liftMap h a) (W z)‖ ≤ 1/4)
    (hz : z ∈ strip) (hw : w ∈ strip) :
    ‖defect (coefficient h a) a W z - defect (coefficient h a) a W w‖ ≤
      deviation (|z.im-w.im| * ‖a‖) := by
  have hd := fun x hx => m.defect_deriv (coefficient_bound hi) (z := x) hx
  unfold deviation
  rw [show (30:ℝ) = 6*5 by norm_num]
  exact vertical_bound (fun _ hx => (hd _ hx).1.differentiableWithinAt) (fun _ hx => (hd _ hx).2)
    (by norm_num [timeBound] : 0 ≤ timeBound*72) (m.jump hi hu he) hz hw

def startBound (R : ℝ) := R+2 + 10^12*(R+3+4*Real.pi)

theorem Incoming.start (m : Incoming a R ρ (liftMap h a) W) (hi : Input h a)
    (hp : 2*(R+1) ≤ a⁻¹.re) : ‖defect (coefficient h a) a W AbelSeam.midpoint‖ ≤ startBound R := by
  have hn := m.positive
  have hl : ‖(R:ℂ)‖ = R := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have he := m.chart.normalized
  have hu : ‖W AbelSeam.midpoint‖ ≤ R+1 := by
    rw [he]
    exact (norm_add_le _ _).trans (by rw [hl,norm_midpoint]; linarith)
  have hv : 1 ≤ ‖W AbelSeam.midpoint‖ := by
    have hs := (m.safe (z := AbelSeam.midpoint) (by norm_num [strip,AbelSeam.midpoint])).1
    linarith [hs.dist_zero,precision_large]
  have hq := departure (hp.trans ((le_abs_self _).trans (abs_re_le_norm _))) hv hu
    (coefficient_bound hi)
  exact (norm_sub_le _ _).trans (by unfold startBound; rw [norm_midpoint]; linarith)

theorem Incoming.absolute (m : Incoming a R ρ (liftMap h a) W)
    (hi : Input h a) (hu : precision*‖a‖ ≤ 1) (he : ∀ z ∈ strip, ‖error (liftMap h a) (W z)‖ ≤ 1/4)
    (hp : 2*(R+1) ≤ a⁻¹.re) (hz : z ∈ strip) :
    ‖defect (coefficient h a) a W z‖ ≤ startBound R + deviation (|z.im| * ‖a‖) := by
  have hm : AbelSeam.midpoint ∈ strip := by norm_num [strip,AbelSeam.midpoint]
  have ht := m.compare hi hu he hz hm
  rw [show AbelSeam.midpoint.im = 0 by norm_num [AbelSeam.midpoint],sub_zero] at ht
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ht (m.start hi hp)).trans (by rw [add_comm]))

end LeanLibrary.SeamTime
