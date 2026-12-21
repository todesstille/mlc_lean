module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Prepare

/-! PhaseWindow — Control. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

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
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

/-- For a prescribed index n use the shot at time m and pull the
target n places back, keeping the angle fixed throughout. -/
def improve (n m : ℕ) (u t : ℂ) :=
  aim n (u,angle m t) - (shot Qzero m t - t)

structure Control (K : Set ℂ) (n m : ℕ) (r : ℝ) : Prop where
  data : Ready K n r
  valid : QuadraticShot.Window m n
  large : r⁻¹ < (m:ℝ)

variable {p : ℂ × ℂ}

theorem Control.slice (h : Control K n m r)
    (ht : t ∈ closedBall (-(n:ℂ)) ((n:ℝ)/2)) :
    angle m t ∈ ball (0:ℂ) r ∧ AnalyticAt ℂ (angle m) t := by
  obtain ⟨hl,hh,_⟩ := disk h.valid.pos ht
  obtain ⟨ha,hne,_⟩ := admissible h.data.radius h.large
    (by linarith [h.valid.pos] : t.re ≤ 0) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hu : (m:ℂ)-t ≠ 0 := by
    intro he
    exact hne (by rw [angle,he,inv_zero])
  exact ⟨ha,(analyticAt_const.fun_sub analyticAt_id).fun_inv hu⟩

theorem Control.joint (h : Control K n m r) (hu : p.1 ∈ K)
    (ht : p.2 ∈ closedBall (-(n:ℂ)) ((n:ℝ)/2)) :
    AnalyticAt ℂ (uncurry (improve n m)) p := by
  obtain ⟨ha,hq⟩ := h.slice ht
  have hh := (h.data.valid _ hu _ ha).2.1
  exact (hh.comp (f := fun q : ℂ × ℂ => (q.1, angle m q.2)) (analyticAt_fst.prod (hq.comp analyticAt_snd))).fun_sub
    (((h.valid.maps _ ht).1.comp analyticAt_snd).fun_sub analyticAt_snd)

theorem Control.contract (h : Control K n m r) (hu : u ∈ K) :
    Small (improve n m u) (-(n:ℂ)) ((n:ℝ)/4) := by
  have hs := h.valid.pos
  refine ⟨by positivity,?_,?_⟩
  · intro t ht
    rw [show 2*((n:ℝ)/4) = n/2 by ring] at ht
    exact (h.joint (p := (u,t)) hu ht).comp (analyticAt_const.prod analyticAt_id)
  intro t ht
  rw [show 2*((n:ℝ)/4) = n/2 by ring] at ht
  have he := (h.data.valid u hu _ (h.slice ht).1).2.2
  have hl := (h.valid.maps t ht).2
  let v := aim n (u,angle m t)
  have hd := dist_triangle (v-(shot Qzero m t-t)) v (-(n:ℂ))
  rw [dist_eq_norm _ v,sub_right_comm,sub_self,zero_sub,norm_neg] at hd
  change dist v _ < _ at he
  unfold improve
  exact hd.trans (by linarith)

end LeanLibrary.PhaseWindow
