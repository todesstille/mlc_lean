module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Control

/-! PhaseWindow — Transfer. -/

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

theorem match_iff :
    improve n m u t = t ↔
      orbit Qzero (angle m t) m = chain n (u,angle m t)^2 := by
  have hn := coeff_ne (show Qzero ∈ baseClass from Or.inl rfl)
  have he : ∀ a b t : ℂ, a - (b-t) = t ↔ b = a := by
    intro x y z
    constructor
    · intro h;linear_combination -h
    · intro h;rw [h];ring
  rw [improve,he,shot,aim,reciprocal,reciprocal,neg_inj,inv_inj,mul_right_inj' hn]

/-- Admissible branches are specified by an actual equality at the
earlier time. This distinguishes the two signs over the same square. -/
structure Transfer (K : Set ℂ) (n m : ℕ) (g : ℂ → ℂ) : Prop where
  continuous : ContinuousOn g K
  analytic : AnalyticOnNhd ℂ g (interior K)
  injective : InjOn g K
  close : ∀ u ∈ K, dist (g u) (-(n:ℂ)) ≤ (n:ℝ)/8
  branch : ∀ u ∈ K, orbit Qzero (angle m (g u)) m =
    chain n (u,angle m (g u))^2
  arrives : ∀ u ∈ K, orbit Qzero (angle m (g u)) (n+m) = u^2
  unique : ∀ u ∈ K, ∀ t ∈ closedBall (-(n:ℂ)) ((n:ℝ)/2),
    orbit Qzero (angle m t) m = chain n (u,angle m t)^2 → t = g u

theorem Control.transfer (h : Control K n m r) : ∃ g, Transfer K n m g := by
  let A := fun _ : ℂ => -(n:ℂ)
  obtain ⟨g,hg⟩ := MovingPhase.select (F := improve n m) (A := A) (X := K)
    (fun u hu => h.contract hu)
  have hd : AnalyticOnNhd ℂ (uncurry (improve n m)) (tube A K ((n:ℝ)/4)) := by
    intro p hp
    exact h.joint hp.1 (closedBall_subset_closedBall (by linarith [h.valid.pos]) hp.2)
  have hc (u) (hu : u ∈ K) : dist (g u) (-(n:ℂ)) ≤ (n:ℝ)/8 := by
    simpa only [A,show (n:ℝ)/4/2 = n/8 by ring] using hg.distance u hu
  have hs (u) (hu : u ∈ K) : Stays n (u,angle m (g u)) :=
    (h.data.valid u hu _ (h.slice (mem_closedBall.mpr
      (by linarith [hc u hu,h.valid.pos]))).1).1
  have he (u) (hu : u ∈ K) := match_iff.mp (hg.equation u hu)
  refine ⟨g,hg.continuous continuousOn_const hd.continuousOn,
    hg.analytic continuousOn_const hd,?_,hc,he,?_,?_⟩
  · intro x hx y hy hxy
    have hh := he x hx
    have hx' := hs x hx
    rw [hxy] at hh hx'
    exact square_inj h.data.positive hx' (hs y hy) (hh.symm.trans (he y hy))
  · intro u hu
    change (twist Qzero (turn (angle m (g u))))^[n+m] criticalValue = _
    rw [iterate_add_apply]
    change (twist Qzero (turn (angle m (g u))))^[n] (orbit Qzero (angle m (g u)) m) = _
    rw [he u hu]
    exact (hs u hu).hits
  intro u hu t ht he'
  apply hg.unique u hu t _ (match_iff.mpr he')
  rwa [show 2*((n:ℝ)/4) = n/2 by ring]

end LeanLibrary.PhaseWindow
