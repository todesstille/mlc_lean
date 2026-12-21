module

public import LeanLibrary.ComplexDynamics.LowerHornClock.Bottom

/-! LowerHornClock — Match. -/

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

/-- The actual sheet at the right end, not just its exponential. -/
theorem match_lower (hi : Input h a) (u : NormalizedTransit.Normalized h a B Y)
    (L : Lift s (band B) Y Z) (hB : 2 ≤ B)
    (hm : MapsTo E₀ (lower H) (band B)) (hc : ContinuousOn E₀ (lower H))
    (ht : Tendsto E₀ (ChildLift.bottom 2) (ChildLift.bottom B))
    (p : ∀ w ∈ lower H, Trip h a n (Y (E₀ w)) (Y w)) (hw : w ∈ lower H) :
    ChildLift.factor s * (Z w - Z (E₀ w)) = travelLog h a n (Y (E₀ w)) := by
  let d := errorTerm h a s n Y Z E₀
  have hb : lower H ⊆ band B := fun _ hz => ⟨hz.1.1,hz.1.2.trans hB⟩
  have hd : ContinuousOn d (lower H) := by
    have hu := u.analytic.continuousOn.comp hc hm
    have hg : ContinuousOn (travelLog h a n ∘ Y ∘ E₀) (lower H) := by
      intro z hz
      exact (regular_log hi (p z hz)).continuousAt.comp_continuousWithinAt (f := Y ∘ E₀) (hu z hz)
    exact ((continuousOn_const.mul (L.cont.comp hc hm)).add hg).sub
      (continuousOn_const.mul (L.cont.mono hb))
  have he {z : ℂ} (hz : z ∈ lower H) : Complex.exp (d z) = 1 :=
    project_error hi u L (hb hz) (hm hz) (p z hz)
  have heq : ∀ᶠ z in ChildLift.bottom 2, d z = d w := by
    filter_upwards [eventually_lower H] with z hz
    exact Complex.isCoveringMap_exp.constOn_of_comp (connected_lower H) hd
      (fun _ hx _ hy => Subtype.ext ((he hx).trans (he hy).symm)) hz hw
  have := nonempty_bottom
  have hh : d w = 0 := tendsto_nhds_unique tendsto_const_nhds
    ((bottom_zero hi u L hB ht n).congr' heq)
  unfold d errorTerm at hh
  linear_combination -hh

theorem height_lower (hw : w ∈ lower H) : H ≤ |w.im| :=
  (show H ≤ -w.im by linarith [show w.im ≤ -H from hw.2]).trans (neg_le_abs _)

theorem low_reading (hi : Input h a) (u : NormalizedTransit.Normalized h a B Y)
    (L : Lift s (band B) Y Z) (hB : 2 ≤ B)
    (p : PhysicalFlight.High h a Y E₀ B r H n) (hr : 1 ≤ a⁻¹.re-5003*r)
    (ht : ∀ z ∈ lower H, (E₀ z).im ≤ z.im + K) (hw : w ∈ lower H) :
    ChildLift.factor s * (Z w - Z (E₀ w)) = travelLog h a n (Y (E₀ w)) := by
  have hm : MapsTo E₀ (lower H) (band B) := by
    intro z hz
    have he := p.position z hz.1 (height_lower hz)
    exact ⟨hr.trans he.1,by linarith [he.2]⟩
  exact match_lower hi u L hB hm (fun z hz =>
    (p.germ z hz.1 (height_lower hz)).1.continuousAt.continuousWithinAt)
    (low_map hm ht) (fun z hz => p.orbit z hz.1 (height_lower hz)) hw

end LeanLibrary.LowerHornClock
