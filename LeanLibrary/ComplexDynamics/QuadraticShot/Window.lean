module

public import LeanLibrary.ComplexDynamics.QuadraticShot.Escape
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear

/-! QuadraticShot — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticShot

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
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

/-- The selected phase disk is macroscopic in the t coordinate even
when m tends to infinity. -/
structure Window (m : ℕ) (s : ℝ) : Prop where
  pos : 0 < s
  maps : ∀ t ∈ closedBall (-(s:ℂ)) (s/2),
    AnalyticAt ℂ (shot Qzero m) t ∧ ‖shot Qzero m t - t‖ ≤ s/10^4

theorem windows :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∀ᶠ m : ℕ in atTop, Window m s := by
  filter_upwards [far_disk] with s h
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with m hm
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨hp,_,hne,he⟩ := hm Qzero (Or.inl rfl) t ht
  exact ⟨analytic_shot hp hne,he⟩

theorem Window.small (h : Window m s) (hu : dist u (-(s:ℂ)) ≤ s/16) :
    Small (fun t => u - (shot Qzero m t - t)) (-(s:ℂ)) (s/4) := by
  have hs := h.pos
  refine ⟨by positivity,?_,?_⟩
  · intro t ht
    rw [show 2*(s/4)=s/2 by ring] at ht
    exact analyticAt_const.fun_sub (((h.maps t ht).1).fun_sub analyticAt_id)
  intro t ht
  rw [show 2*(s/4)=s/2 by ring] at ht
  have he := (h.maps t ht).2
  have hd := dist_triangle (u-(shot Qzero m t-t)) u (-(s:ℂ))
  rw [dist_eq_norm _ u,sub_right_comm,sub_self,zero_sub,norm_neg] at hd
  linarith

theorem Window.solve (h : Window m s) (hu : dist u (-(s:ℂ)) ≤ s/16) :
    ∃! t, t ∈ closedBall (-(s:ℂ)) (s/4) ∧ shot Qzero m t = u := by
  have hh := (h.small hu).fixed
  convert hh using 1
  funext t
  apply propext
  simp only [sub_sub_eq_add_sub]
  constructor <;> rintro ⟨a,b⟩ <;> refine ⟨a,?_⟩
  · rw [b];abel
  · linear_combination -b

theorem Window.bilipschitz (h : Window m s)
    (hx : x ∈ closedBall (-(s:ℂ)) (s/4)) (hy : y ∈ closedBall (-(s:ℂ)) (s/4)) :
    dist x y / 2 ≤ dist (shot Qzero m x) (shot Qzero m y) ∧
    dist (shot Qzero m x) (shot Qzero m y) ≤ 3/2 * dist x y := by
  have hl := (h.small (u := -(s:ℂ)) (by rw [dist_self]; linarith [h.pos])).lipschitz hx hy
  rw [dist_eq_norm,show -(s:ℂ)-(shot Qzero m x-x)-(-(s:ℂ)-(shot Qzero m y-y)) =
      (x-y)-(shot Qzero m x-shot Qzero m y) by abel,dist_eq_norm] at hl
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · linarith [norm_le_norm_sub_add (x-y) (shot Qzero m x-shot Qzero m y)]
  · rw [norm_sub_rev (x-y)] at hl
    linarith [norm_le_norm_sub_add (shot Qzero m x-shot Qzero m y) (x-y)]

end LeanLibrary.QuadraticShot
