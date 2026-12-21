module

public import LeanLibrary.ComplexDynamics.LiftPassage.Passage

/-! Choose uniform constants for the forward passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {D₀ r R₀ : ℝ}

def initial (h : ℂ → ℂ) (a : ℂ) (R : ℝ) := solution (liftMap h a) R

structure Parameters (D₀ r R₀ ε ρ D R : ℝ) : Prop where
  setup : Window D₀ r R₀ ε ρ
  large : precision ≤ D
  exclusion : D₀ ≤ D
  entry : R₀ ≤ R
  distance : 16*D ≤ R

theorem parameters (hp : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ D₀ r R₀ ε D R : ℝ, Parameters D₀ r R₀ ε ρ D R := by
  obtain ⟨D₀,r,R₀,ε,hb⟩ := uniform_window hp hr
  let D := max precision D₀
  exact ⟨D₀,r,R₀,ε,D,max R₀ (16*D),hb,le_max_left _ _,le_max_right _ _,le_max_left _ _,
    le_max_right _ _⟩

theorem Parameters.start (p : Parameters D₀ r R₀ ε ρ D R)
    (hh : h ∈ baseClass) (ha : a ∈ ball (0:ℂ) r) (hs : sector a)
    (hu : 32*R ≤ a⁻¹.re) : Passage h a D R ρ (initial h a R) := by
  have b : Range a R D := ⟨hs,p.large,p.distance,hu⟩
  have hp := b.large
  have hr : 0 < R := by linarith [p.distance]
  have hx := p.setup.provides h hh a ha hs.1
  have hc := p.setup.chart hh ha hs (p.entry.trans (le_abs_self R))
    (by rw [abs_of_pos hr]; linarith [le_abs_self a⁻¹.re])
  have he : ε ≤ 1 := by
    linarith [p.setup.budget,p.setup.slope,p.setup.step,
      mul_le_mul_of_nonneg_right cost_ge p.setup.step.le]
  have hw (w : ℂ) (hw : w ∈ theta a D₀) : ‖error (liftMap h a) w‖ ≤ 1/4 :=
    (hx.uniform.2 w hw).trans (by linarith)
  have ht : precision*‖a‖ ≤ 1 := by
    have hl : precision ≤ ‖a⁻¹‖ :=
      by linarith [p.large,p.distance,le_abs_self a⁻¹.re,abs_re_le_norm a⁻¹]
    have hn := mul_le_mul_of_nonneg_right hl (norm_nonneg a)
    rwa [norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs.1)] at hn
  exact ⟨⟨⟨hc.fundamental,p.setup.slope,hs,by linarith [p.large,p.distance],by linarith⟩,
      hx.input,ht,fun _ hz => hw _ (hc.safe hz),by linarith [p.distance]⟩,b,
    restrict_lift hx.lift (theta_mono p.exclusion),fun _ hz => hw _ (theta_mono p.exclusion hz)⟩

theorem Parameters.radius (p : Parameters D₀ r R₀ ε ρ D R) (M : ℝ) :
    ∃ δ > 0, δ ≤ r ∧ ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
      sector a ∧ 32*R ≤ a⁻¹.re ∧ M ≤ a⁻¹.re := by
  let L := max 1 (max (32*R) M)
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr := p.setup.radius
  refine ⟨min r (1/(4*L)),by positivity,min_le_left _ _,?_⟩
  intro t ht hn hs
  have hm : sector t := ⟨hn,hs.trans (le_abs_self _)⟩
  have hh := hm.spacing hL (lt_min_iff.mp (mem_ball_zero_iff.mp ht)).2.le
  have he : 0 ≤ t⁻¹.re := by
    rw [inv_re]
    exact div_nonneg ((abs_nonneg _).trans hs) (normSq_nonneg _)
  rw [abs_of_nonneg he] at hh
  have h₁ : 32*R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : M ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hm,by linarith,by linarith⟩

end LeanLibrary.LiftPassage
