module

public import LeanLibrary.ComplexDynamics.LowerHornClock.Match

/-! LowerHornClock — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornClock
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

/-- The extra depth is an exact integer. The error stays bounded independently of it. -/
theorem center (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (he : eligible D r N n (w+t))
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re) :
    ‖(PhysicalFlight.entry h a D W N l t w - a⁻¹) - (w - (↑(l-n) : ℂ))‖ ≤ 230*r := by
  rw [(entry_pad p hn win he hm ht).1]
  unfold PhysicalFlight.entry
  convert (high_start p hn win he).2.2.2 using 2
  ring

structure LowerReturn (h : ℂ → ℂ) (a s : ℂ) (Y Z E₀ : ℂ → ℂ)
    (B H r : ℝ) (n l : ℕ) : Prop where
  position : MapsTo E₀ (lower H) (band B)
  center_bound : ∀ w ∈ lower H, ‖(E₀ w - a⁻¹) - (w - (↑(l-n) : ℂ))‖ ≤ 230*r
  trip : ∀ w ∈ lower H, Trip h a l (Y (E₀ w)) (Y w)
  reading : ∀ w ∈ lower H, ChildLift.factor s * (Z w - Z (E₀ w)) =
    travelLog h a l (Y (E₀ w))

/-- The lower end calibrates either sign of the parent projection. -/
theorem from_passage (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a) (win : HighTransit.Window a D r N n)
    (d : Transport h U a t (projected h a W N) Y N m B ε) (e : Room a t B r)
    (b : Band t r N n) (hD : 0 ≤ D) (hk : ‖t‖ ≤ K) (hB : 2 ≤ B)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (u : NormalizedTransit.Normalized h a B Y) (L : Lift s (band B) Y Z) :
    LowerReturn h a s Y Z (PhysicalFlight.entry h a D W N l t) B
      (PhysicalFlight.threshold D n K) r n l := by
  let H₀ := PhysicalFlight.threshold D n K
  have hc := both_ends p hn hv win d e b hD hk hB hm ht
  have hr : 1 ≤ a⁻¹.re-5003*(r+l) := by
    linarith [win.budget,tolerance_pos,Nat.cast_nonneg (α := ℝ) l]
  have hw (z : ℂ) (hz : z ∈ lower H₀) :=
    center p hn win (PhysicalFlight.sufficient b hz.1 hD hk (height_lower hz)).2 hm ht
  refine ⟨?_,hw,fun z hz => hc.orbit z hz.1 (height_lower hz),?_⟩
  · intro z hz
    have hh := hc.position z hz.1 (height_lower hz)
    exact ⟨hr.trans hh.1,by linarith [hh.2]⟩
  intro z hz
  apply low_reading p.control.input u L hB hc hr (K := a⁻¹.im+230*r) _ hz
  intro x hx
  have hh := (abs_le.mp ((abs_im_le_norm _).trans (hw x hx))).2
  simp only [sub_im,natCast_im] at hh
  linarith

end LeanLibrary.LowerHornClock
