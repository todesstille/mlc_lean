module

public import LeanLibrary.ComplexDynamics.HornLimit.Punctured

/-! HornLimit — Center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornLimit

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

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

theorem slice (h : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ) :
    AnalyticOnNhd ℂ (horn G u) (ball (0:ℂ) (3/2)) :=
  (project_analytic (h.motion.normal.normal _ hu) _).mono (h.domain hu)

theorem small (h : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
    (hz : z ∈ closedBall (0:ℂ) 1) :
    ‖horn G u z‖ ≤ 17496 * ‖z‖ := by
  have hd : closedBall (0:ℂ) 1 ⊆ ball 0 (3/2) := closedBall_subset_ball (by norm_num)
  have he := slope_bound one_pos (by norm_num : (0:ℝ) ≤ 4374)
    ((slice h hu).mono hd) (fun _ hw => h.bound hu (hd hw))
    (mem_ball_self (x := (0:ℂ)) (by norm_num)) _ hz
  have hh := LeanLibrary.MovingMark.dslope_identity (horn G u) 0 z
  rw [sub_zero,(h.multiplier hu).1,sub_zero] at hh
  rw [← hh,norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem origin (b : Run d p l C δ P Q) :
    Joint (fun i => horn (Q i) (p i)) 0 (renorm 0) := by
  rw [parabolic.2.1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he := (point_limit (x := (0:ℂ))).norm.const_mul 17496
  rw [norm_zero,mul_zero] at he
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [index_limit.eventually (b.data.and b.member),
    point_limit.eventually (closedBall_mem_nhds 0 one_pos)] with q hq hz
  exact small hq.1 hq.2 hz

def fieldOfView := LeanLibrary.HornRamification.projected ∩ ball (0:ℂ) (3/2)

theorem limit (b : Run d p l C δ P Q) (hC : 0 < C) (hz : z ∈ fieldOfView) :
    Joint (fun i => horn (Q i) (p i)) z (renorm z) := by
  obtain ⟨hz,ht⟩ := hz
  rcases hz with h|⟨t,hh,rfl⟩
  · rw [show z = 0 from h];exact origin b
  · exact nonzero b hC hh ht

end LeanLibrary.HornLimit
