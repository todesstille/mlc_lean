module

public import LeanLibrary.ComplexDynamics.MovingPhase.Selection

/-! MovingPhase — Regularity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingPhase

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.StripCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


open scoped NNReal
variable {X Y : Set ℂ} {d : ℂ → ℂ}

def tube (A : ℂ → ℂ) (X : Set ℂ) (r : ℝ) :=
  {p : ℂ × ℂ | p.1 ∈ X ∧ p.2 ∈ closedBall (A p.1) r}

theorem Selection.continuous (h : Selection F A X r g)
    (ha : ContinuousOn A X) (hf : ContinuousOn (uncurry F) (tube A X r)) :
    ContinuousOn g X := by
  have hb (w) (hw : w ∈ X) := mem_closedBall_self (x := A w) (h.local_map w hw).pos.le
  apply (h.limit (Subset.refl _) hb).continuousOn
  apply Eventually.frequently
  refine Eventually.of_forall fun n => ?_
  induction n with
  | zero => exact ha
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact hf.comp (continuousOn_id.prodMk ih) (fun w hw => ⟨hw,(h.approx hw (hb w hw) n).1⟩)

theorem Selection.analytic_aux (h : Selection F A X r g) (ho : IsOpen Y) (hy : Y ⊆ X)
    (hz : ∀ w ∈ Y, z ∈ closedBall (A w) r)
    (hf : AnalyticOnNhd ℂ (uncurry F) (tube A X r)) : AnalyticOnNhd ℂ g Y := by
  apply DifferentiableOn.analyticOnNhd _ ho
  have hu := h.limit (f := fun _ => z) hy hz
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ ho
  apply Eventually.of_forall
  intro n
  apply AnalyticOnNhd.differentiableOn
  induction n with
  | zero => exact fun _ _ => analyticAt_const
  | succ n ih =>
    intro w hw
    simp only [iterate_succ_apply']
    exact (hf (w,(F w)^[n] z) ⟨hy hw,(h.approx (hy hw) (hz w hw) n).1⟩).comp (f := fun x => (x,(F x)^[n] z))
      (analyticAt_id.prod (ih w hw))

/-- The anchor is only required to be continuous, even in the
holomorphic conclusion. -/
theorem Selection.analytic (h : Selection F A X r g) (ha : ContinuousOn A X)
    (hf : AnalyticOnNhd ℂ (uncurry F) (tube A X r)) :
    AnalyticOnNhd ℂ g (interior X) := by
  intro x hx
  have hy : ContinuousAt A x := (ha x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.mp hx)
  have he := hy.preimage_mem_nhds (ball_mem_nhds (A x) (h.local_map x (interior_subset hx)).pos)
  obtain ⟨Y,hY,ho,hy⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hx) he)
  exact h.analytic_aux ho (hY.trans inter_subset_left) (z := A x)
    (fun w hw => mem_closedBall.mpr (by rw [dist_comm];exact (mem_ball.mp (hY hw).2).le)) hf x hy

end LeanLibrary.MovingPhase
