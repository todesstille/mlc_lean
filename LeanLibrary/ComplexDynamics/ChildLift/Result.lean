module

public import LeanLibrary.ComplexDynamics.ChildLift.Cuts

/-! ChildLift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildLift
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

/-- The normalized logarithmic coordinate and its exact integer on the
entire child band, before imposing any parent-band bounds. -/
theorem signed_clock (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hc : Input (restriction φ) v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ))
    (u : NormalizedTransit.Normalized (restriction φ) v P Y) :
    ∃ Z, Lift s (band P) Y Z ∧ AnalyticOn ℂ Z (band P) ∧ InjOn Z (band P) ∧
      (∃ c, Tendsto Z (bottom P) (𝓝 c)) ∧
      ∀ z ∈ band (P-1), transition s (angle h a s) φ (Z z) (Z (z+1)) ∧
        elapsed s (angle h a s) l E φ (Z z) (Z (z+1)) = k.natAbs := by
  obtain ⟨L,hL⟩ := normalized_lift q.sign u
  obtain ⟨hv,he⟩ := PanelCalibration.digit q g f hm ht hs hc hd hu
  exact ⟨L,hL,lift_analytic hL u.analytic,lift_inj hL u.univalent,low_lift hL u hc,
    fun _ hz => ⟨lifted_step g u hv hL hz,constant_time q g u hc hv he hL hz⟩⟩

/-- Kapiamba 4.13(3), in a single translated chart wherever that chart
straddles the marked return. No length ratio is imposed on the two levels. -/
theorem one_chart {S₀ : Set ℂ} (hh : CriticalInverse.Based h S₀)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h (PetalExtension.source S₀ a) a U B r n H D W N t)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hc : Input (restriction φ) v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ))
    (u : NormalizedTransit.Normalized (restriction φ) v P Y) :
    ∃ Z, Lift s (band P) Y Z ∧ AnalyticOn ℂ Z (band P) ∧ InjOn Z (band P) ∧
      ∀ z ∈ band (P-1), ∀ i : ℤ, straddles s B E (Z z+i) (Z (z+1)+i) →
        Travel (twist h (turn a)) (PetalExtension.source S₀ a) k.natAbs
          (U (Z z+i)) (U (Z (z+1)+i)) := by
  obtain ⟨Z,hZ,ha,hj,_,he⟩ := signed_clock q g f hm ht hs hc hd hu u
  exact ⟨Z,hZ,ha,hj,fun z hz _ hi => translates q g (he z hz).1 (he z hz).2
    rfl (within_source q.normal hh) hi⟩

end LeanLibrary.ChildLift
