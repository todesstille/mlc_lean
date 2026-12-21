module

public import LeanLibrary.ComplexDynamics.BandContinuation.Propagate

/-! BandContinuation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

variable {j' k' : ℤ} {p q r' : ℕ}

/-- The clock is checked on the actual entire overlap. A single witness
near the marked end determines the physical branch everywhere. -/
theorem continuation (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G)
    (q : Full h (PetalExtension.source V a) a s U B l E)
    (g : Rotated s b (projection s E) φ) (hm : 0 < m)
    (L : Lift s (band P) Y Z) (hy : AnalyticOnNhd ℂ Y (band P)) (hP : 1 ≤ P)
    (he : ∀ w ∈ band (P-1), transition s b φ (Z w) (Z (w+1)) ∧
      elapsed s b l E φ (Z w) (Z (w+1)) = m)
    (hc : MapsTo Z (band P) (cover H))
    (hx : x ∈ band (P-1)) (hl : narrow (Z x)) (hr : narrow (Z (x+1)))
    (hx' : 0 < (Z (x+1)).re) :
    ∃ F : ℂ → ℂ, F 1 = criticalValue ∧ AnalyticOnNhd ℂ F (band P) ∧
      EqOn F (joint h a G U H ∘ Z) (band P) ∧
      ∀ z ∈ band (P-1), Travel (twist h (turn a)) (PetalExtension.source V a) m
        (F z) (F (z+1)) := by
  obtain ⟨W,hW,ha,hw⟩ := extend L hy hP
  have ht : MapsTo W (band P) (cover H) := fun z hz => by rw [hw hz]; exact hc hz
  refine ⟨joint h a G U H ∘ W,?_,?_,?_,?_⟩
  · rw [comp_apply,hW.mark,mid_value (by simp [narrow] : narrow 0),point_mark c]
  · exact fun z hz => (CriticalUnion.analytic d c p _ (ht hz)).comp (ha z hz)
  · intro z hz
    rw [comp_apply,comp_apply,hw hz]
  intro z hz
  refine propagate (Z := W) (T := fun z => W (z+1)) d c p q g hm
    (convex_band _).isPreconnected (ha.mono (fun _ hz => ChildLift.left hz))
    (fun z hz => (ha _ (ChildLift.right hz)).fun_comp (f := fun z => z+1)
      (analyticAt_id.fun_add analyticAt_const))
    (fun _ h => ht (ChildLift.left h)) (fun _ h => ht (ChildLift.right h)) ?_
    hx ?_ ?_ ?_ hz
  · intro z h
    rw [hw (ChildLift.left h),hw (ChildLift.right h)]
    exact he _ h
  · rwa [hw (ChildLift.left hx)]
  · rwa [hw (ChildLift.right hx)]
  rwa [hw (ChildLift.right hx)]

end LeanLibrary.BandContinuation
