module

public import LeanLibrary.ComplexDynamics.PhaseTargets.Targets

/-! PhaseTargets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseTargets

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
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- The compact set of targets and its motion can be chosen before N.
This gives a common bound for the phase and the branchwise inverse. -/
theorem analytic_targets {Y : ℂ × ℂ → ℂ} (hk : IsCompact K)
    (hy : ∀ u ∈ K, AnalyticAt ℂ Y (u,0)) (hi : ∀ u ∈ K, Y (u,0) ∈ X) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P g, Realizes P (target Y N) K B N g ∧
      AnalyticOnNhd ℂ g (interior K) := by
  let L := (fun u : ℂ => Y (u,0)) '' K
  have hc : IsCompact L := hk.image_of_continuousOn (fun u hu =>
    ((hy u hu).comp (f := fun z : ℂ => (z,(0:ℂ))) (analyticAt_id.prod analyticAt_const)).continuousAt.continuousWithinAt)
  obtain ⟨S,ho,hS,_,B,hB,h⟩ := charts hc (image_subset_iff.mpr (fun u hu => hi u hu))
  refine ⟨B,hB,?_⟩
  have hm (u) (hu : u ∈ K) : Y (u,0) ∈ S := hS (mem_image_of_mem _ hu)
  filter_upwards [h,target_ready B hk ho hy hm] with N hn hh
  obtain ⟨P,hP⟩ := hn
  obtain ⟨g,hg⟩ := hP.realize hh.1
  exact ⟨P,g,hg,hg.analytic (hh.2.mono
    (prod_mono_right (closedBall_subset_closedBall (by linarith))))⟩

def unrotate (p : ℂ × ℂ) := turn (-p.2/2)*p.1

theorem unrotate_analytic (p : ℂ × ℂ) : AnalyticAt ℂ unrotate p :=
  (analyticAt_const.fun_mul (analyticAt_snd.neg.fun_div analyticAt_const
    (by norm_num))).cexp'.fun_mul analyticAt_fst

/-- Cancel the last twist exactly. The value one step later is
independent of the varying angle. -/
theorem untwisted_target (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ g : ℂ → ℂ,
      ContinuousOn g K ∧ AnalyticOnNhd ℂ g (interior K) ∧ InjOn g K ∧
      ∀ u ∈ K, ‖g u‖ ≤ B ∧
        turn (angle N (g u)) * orbit Qzero (angle N (g u)) N = u^2 ∧
        orbit Qzero (angle N (g u)) (N+1) = Qzero (u^2) := by
  obtain ⟨B,hB,h⟩ := analytic_targets (Y := unrotate) hk (fun _ _ => unrotate_analytic _)
    (fun u hu => by simpa [unrotate,turn_jet.2.1] using hi hu)
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with N hn
  obtain ⟨P,g,hg,ha⟩ := hn
  refine ⟨g,hg.continuous,ha,hg.injective ?_,?_⟩
  · intro t _ u _ v _ he
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) he
  intro u hu
  have he : turn (angle N (g u)) * orbit Qzero (angle N (g u)) N = u^2 := by
    rw [hg.orbit_eq _ hu,target,unrotate,mul_pow,← mul_assoc,squared_turn,one_mul]
  exact ⟨hg.small u hu,he,by rw [orbit_step,he]⟩

end LeanLibrary.PhaseTargets
