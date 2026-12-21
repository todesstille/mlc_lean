module

public import LeanLibrary.ComplexDynamics.UpperHornAnchor.Descent

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Schwarz

/-! UpperHornAnchor — Decay. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UpperHornAnchor
open LeanLibrary.LowerHornClock
open LeanLibrary.TransportWinding
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {E₀ : ℂ → ℂ}

def radAt (H : ℝ) := Real.exp (-2*Real.pi*H/1)

theorem SeamData.disk (d : SeamData f H K) :
    DifferentiableOn ℂ (Periodic.cuspFunction 1 (f ∘ wrap)) (ball 0 (radAt H)) ∧
    MapsTo (Periodic.cuspFunction 1 (f ∘ wrap)) (ball 0 (radAt H)) (closedBall 0 K) := by
  let F := Periodic.cuspFunction 1 (f ∘ wrap)
  have he (x : ℂ) (hx : x ∈ ball (0:ℂ) (radAt H)) :
      DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ K := by
    rcases eq_or_ne x 0 with rfl | hn
    · have h₀ := d.above (z := (H+1:ℝ)*I) (by simp)
      refine ⟨d.at_zero.1,?_⟩
      rw [show F 0 = 0 from d.at_zero.2,norm_zero]
      exact (norm_nonneg _).trans h₀.2
    let u := Periodic.invQParam 1 x
    have hu : Periodic.qParam 1 u = x := Periodic.qParam_right_inv one_ne_zero hn
    have hd := d.above (z := u) ((Periodic.norm_qParam_lt_iff zero_lt_one H u).mp
      (by rw [hu];exact mem_ball_zero_iff.mp hx))
    rw [← hu]
    refine ⟨Periodic.differentiableAt_cuspFunction one_ne_zero (periodic_wrap f) hd.1,?_⟩
    rw [show F (Periodic.qParam 1 u) = _ from
      Periodic.eq_cuspFunction one_ne_zero (periodic_wrap f) u]
    exact hd.2
  exact ⟨fun x hx => (he x hx).1.differentiableWithinAt,fun x hx =>
    mem_closedBall_zero_iff.mpr (he x hx).2⟩

theorem SeamData.decay (d : SeamData f H K) (hz : z ∈ roof H) :
    ‖f z‖ ≤ K * Real.exp (-2*Real.pi*(z.im-H)) := by
  obtain ⟨hd,hb⟩ := d.disk
  have hc : Periodic.qParam 1 z ∈ ball (0:ℂ) (radAt H) :=
    mem_ball_zero_iff.mpr ((Periodic.norm_qParam_lt_iff zero_lt_one H z).mpr hz.2)
  have hm := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (by rwa [d.at_zero.2] :
    MapsTo _ _ (closedBall _ K)) hc
  rw [d.at_zero.2,Periodic.eq_cuspFunction one_ne_zero (periodic_wrap f),d.read hz,
    dist_zero_right,dist_zero_right,Periodic.norm_qParam,radAt] at hm
  convert hm using 1
  rw [show -2 * Real.pi * (z.im - H) = -2 * Real.pi * z.im/1 - -2 * Real.pi * H/1 by ring,
    Real.exp_sub]
  ring

end LeanLibrary.UpperHornAnchor
