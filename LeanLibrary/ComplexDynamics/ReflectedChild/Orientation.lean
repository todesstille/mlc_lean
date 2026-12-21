module

public import LeanLibrary.ComplexDynamics.CalibratedPanel.Result
public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Result

/-! The other sector for a child chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedChild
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

theorem input {a : ℂ} (d : Input h a) : Input (mirror h) (angleMirror a) := by
  refine ⟨mirror_base d.base,by simp [angleMirror,d.nonzero],by simpa [angleMirror] using d.small,
    mirror_window d.window_mem,?_,?_⟩
  · rw [mirror_fixed_point d.base d.window_mem]
    simpa [angleMirror] using d.lower
  rw [mirror_fixed_point d.base d.window_mem]
  simpa [angleMirror] using d.upper

theorem flip_input (d : Input (mirror h) (angleMirror a)) : Input h a := by
  simpa only [mirror_twice,mirror_twice_angle] using input d

theorem flip (hs : Sign s) (z : ℂ) :
    liftPoint s (conj z) = conj (liftPoint (-s) z) := by
  rcases hs with rfl|rfl <;> norm_num [map_ofNat,liftPoint,criticalValue,cylinder,CylinderProjection.factor,kappa,← Complex.exp_conj]

theorem flip_sign (hs : Sign s) : Sign (-s) := by
  rcases hs with rfl|rfl <;> simp [Sign]

theorem conj_band (hz : z ∈ band B) : conj z ∈ band B := by
  simpa only [band,AttractingSector.target,mem_ofPred_eq,conj_re] using hz

theorem reflected_lift (L : Lift (-s) (band P) Y Z) (hs : Sign s) :
    Lift s (band P) (mirror Y) (mirror Z) := by
  refine ⟨hs,continuous_conj.comp_continuousOn (L.cont.comp continuous_conj.continuousOn
    (fun _ hz => conj_band hz)),?_,by simp [mirror,L.mark]⟩
  intro z hz
  rw [mirror,flip hs,L.projects _ (conj_band hz),mirror]

theorem child_step (g : Rotated s b (projection s E) φ)
    (u : NormalizedTransit.Normalized (mirror (restriction φ)) (angleMirror v) P Y)
    (hv : turn (-b) = turn v) (L : Lift (-s) (band P) Y Z) (hz : z ∈ band (P-1)) :
    transition s b φ (conj (Z z)) (conj (Z (z+1))) := by
  have hh : turn v * conj (Y z) ∈ ball (0:ℂ) (1/2) := by
    have hu := u.small z (ChildLift.left hz)
    rw [← mirror_rotation,norm_mul,Complex.norm_conj] at hu
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_conj]
    linarith
  obtain ⟨y,hy,he⟩ := g.normal.based.contains hh
  rw [transition,flip g.sign,flip g.sign,L.projects _ (ChildLift.left hz),L.projects _ (ChildLift.right hz),
    PanelDisplacement.active,mem_ofPred_eq,hv]
  have hf := (u.abel _ (ChildLift.left hz) _ (ChildLift.right hz)).mpr rfl
  rw [← reflected_map,mirror] at hf
  exact ⟨⟨⟨y,domain_sub hy,he⟩,by simpa using (u.avoids (ChildLift.left hz)).1⟩,
    by rw [← hf,starRingEnd_self_apply]⟩

end LeanLibrary.ReflectedChild
