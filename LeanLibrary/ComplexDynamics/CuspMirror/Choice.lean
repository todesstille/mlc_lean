module

public import LeanLibrary.ComplexDynamics.CuspMirror.Simple

/-! CuspMirror — Choice. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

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
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def advance (g : ℂ → ℂ) (n : ℕ) (u : ℂ) := g u + n

theorem advance_chart (hg : Transfer S n m g) (hn : 0 < n) :
    PhaseTargets.Chart (advance g n) (interior S) ((n:ℝ)/8) (n+m) := by
  refine ⟨by positivity,fun u hu => (hg.analytic u hu).fun_add analyticAt_const,
    fun _ hx _ hy he => hg.injective (interior_subset hx) (interior_subset hy)
      (add_right_cancel he),?_,?_⟩
  · intro u hu
    simpa only [advance,dist_eq_norm,sub_neg_eq_add] using hg.close u (interior_subset hu)
  · intro u hu
    rw [advance,PhaseWindow.shift,hg.arrives _ (interior_subset hu)]

theorem change_time (he : N = n+m) (t : ℂ) :
    angle N t = angle m (t-n) := by
  subst N
  simp only [angle,Nat.cast_add];congr 1;ring

theorem start_iff (he : N = n+m) (u t : ℂ) :
    (quadraticMap (OuterBridge.plane N t))^[m+1] 0 = seed n u (angle N t) ↔
    orbit Qzero (angle m (t-n)) m =
      chain n (target unrotate N u t,angle m (t-n))^2 := by
  rw [OuterBridge.plane,critical_link,seed,PhaseTargets.target,change_time he t]
  unfold LiftedFamily.affine
  simp only [add_left_inj,mul_right_inj' (scale_ne _)]

theorem original {Q : ℂ → ℂ} (he : N = n+m) (hg : Transfer S n m g)
    (hy : Admissible (target unrotate N) K (interior S) ((n:ℝ)/8))
    (hq : Realizes (advance g n) (target unrotate N) K ((n:ℝ)/8) N Q)
    (hu : u ∈ K) :
    (quadraticMap (OuterBridge.plane N (Q u)))^[m+1] 0 = seed n u (angle N (Q u)) := by
  apply (start_iff he _ _).mpr
  have ha := hq.branch u hu
  have hb : Q u ∈ closedBall (0:ℂ) (4*((n:ℝ)/8)) :=
    mem_closedBall_zero_iff.mpr (by linarith [hq.small u hu,norm_nonneg (Q u)])
  have ht := hg.branch _ (interior_subset (hy.maps _ hu hb))
  rw [show g (target unrotate N u (Q u)) = Q u - n from eq_sub_of_add_eq ha] at ht
  exact ht

theorem determined {Q : ℂ → ℂ} (he : N = n+m) (hg : Transfer S n m g)
    (hy : Admissible (target unrotate N) K (interior S) ((n:ℝ)/8))
    (hq : Realizes (advance g n) (target unrotate N) K ((n:ℝ)/8) N Q)
    (hu : u ∈ K) (ht : ‖t‖ ≤ (n:ℝ)/2)
    (hh : (quadraticMap (OuterBridge.plane N t))^[m+1] 0 = seed n u (angle N t)) :
    t = Q u := by
  have hb : t ∈ closedBall (0:ℂ) (4*((n:ℝ)/8)) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  apply hq.unique u hu t hb
  have hl : t-(n:ℂ) ∈ closedBall (-(n:ℂ)) ((n:ℝ)/2) := by
    simpa [mem_closedBall,dist_eq_norm] using ht
  have hh' := hg.unique _ (interior_subset (hy.maps _ hu hb)) _ hl ((start_iff he _ _).mp hh)
  rw [advance,← hh',sub_add_cancel]

end LeanLibrary.CuspMirror
