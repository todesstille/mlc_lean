module

public import LeanLibrary.ComplexDynamics.TransitBounds.Distortion

/-! TransitBounds — Profile. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitBounds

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
open LeanLibrary.MeridianArc LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

variable {L : Ultrafilter ℕ} {d : ℕ → ℕ}

def profile (L : Ultrafilter ℕ) (d : ℕ → ℕ) (x : ℂ) :=
  (L : Filter ℕ).limUnder (fun j => picture (d j) x)

theorem profile_limit (hd : Tendsto d (L : Filter ℕ) atTop) (x : ℂ) :
    Tendsto (fun j => picture (d j) x) (L : Filter ℕ) (𝓝 (profile L d x)) := by
  obtain ⟨C,_,h⟩ := normal ‖x‖
  let F := fun j => picture (d j) x
  have hh : ∀ᶠ j in (L : Filter ℕ), F j ∈ closedBall 0 C := by
    filter_upwards [hd.eventually h] with j hj
    exact mem_closedBall_zero_iff.mpr (hj x (mem_closedBall_zero_iff.mpr le_rfl)).2
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds (L.map F)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map];exact hh)
  have he : Tendsto F (L : Filter ℕ) (𝓝 y) := by
    rw [Ultrafilter.coe_map] at hy;exact hy
  rw [show profile L d x = y from he.limUnder_eq]
  exact he

theorem profile_uniform (hd : Tendsto d (L : Filter ℕ) atTop) :
    TendstoLocallyUniformly (fun j => picture (d j)) (profile L d) (L : Filter ℕ) := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he x
  obtain ⟨C,hC,h⟩ := distortion (‖x‖+1)
  have hx : x ∈ closedBall (0:ℂ) (‖x‖+1) := mem_closedBall_zero_iff.mpr (by linarith)
  refine ⟨ball x (min 1 (ε/3/C)),ball_mem_nhds _ (by positivity),?_⟩
  filter_upwards [hd.eventually h, Metric.tendsto_nhds.mp (profile_limit hd x)
    (ε/3) (by positivity)] with j hj hh
  intro y hy
  obtain ⟨hl,hu⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hy' : y ∈ closedBall (0:ℂ) (‖x‖+1) :=
    mem_closedBall_zero_iff.mpr (by rw [dist_eq_norm] at hl;linarith [norm_le_norm_sub_add y x])
  have ht : dist (profile L d y) (profile L d x) ≤ C*dist y x :=
    le_of_tendsto ((profile_limit hd y).dist (profile_limit hd x))
      ((hd.eventually h).mono fun _ hn => hn.2 _ hy' _ hx)
  rw [lt_div_iff₀ hC,mul_comm] at hu
  have hh' := hj.2 _ hy' _ hx
  rw [dist_comm] at hh hh'
  exact lt_of_le_of_lt (dist_triangle _ (profile L d x) _)
    (by linarith [dist_triangle (profile L d x) (picture (d j) x) (picture (d j) y)])

theorem profile_entire (hd : Tendsto d (L : Filter ℕ) atTop) :
    Differentiable ℂ (profile L d) := by
  intro z
  obtain ⟨_,_,h⟩ := normal (‖z‖+1)
  have hz : z ∈ ball (0:ℂ) (‖z‖+1) := mem_ball_zero_iff.mpr (by linarith)
  apply DifferentiableOn.differentiableAt _ (isOpen_ball.mem_nhds hz)
  apply (profile_uniform hd).tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  filter_upwards [hd.eventually h] with j hj
  exact fun _ hw => (hj _ (ball_subset_closedBall hw)).1.differentiableAt.differentiableWithinAt

end LeanLibrary.TransitBounds
