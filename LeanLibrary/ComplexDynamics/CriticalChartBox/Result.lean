module

public import LeanLibrary.ComplexDynamics.CriticalChartBox.Uniform

/-! CriticalChartBox — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartBox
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

def Realized (h : ℂ → ℂ) (S₀ : Set ℂ) (a : ℂ) (m : ℕ) (R H : ℝ) (F : ℂ → ℂ) :=
  F 1 = criticalValue ∧ AnalyticOnNhd ℂ F (box R H) ∧ InjOn F (box R H) ∧
  ∀ z ∈ box (R-1) H, Travel (twist h (turn a)) (PetalExtension.source S₀ a)
    m (F z) (F (z+1))

theorem physical_box {D₀ : ℝ}
    (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h (PetalExtension.source S₀ a) a U B r n D₀ D W N t)
    (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n D₀ D W N t φ) (hc : Input (restriction φ) v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ)) (hk : k ≠ 0)
    (u : NormalizedTransit.Normalized (restriction φ) v P Y)
    (hw : R ≤ P) (d : Approx (restriction φ) Y R H) :
    Realized h S₀ a k.natAbs R H (CriticalChartStep.chart a s G U Y) := by
  obtain ⟨Z,hZ,_,_,_,hz⟩ := signed_clock q g f hm ht hs hc hd hu u
  obtain ⟨hsl,hpos⟩ := d.tests q.sign
  obtain ⟨hmk,ha,hi,_,hp⟩ := continuation c p q g (Int.natAbs_pos.mpr hk) u hZ hz
    (convex_box R H).isPreconnected (box_band hw) (mark_in d.width d.height) hsl
    (convex_box (R-1) H).isPreconnected (fun _ hw' => before hw') (fun _ hw' => after hw')
    (box_witness q.sign d.width d.height).1 hpos
  exact ⟨hmk,ha,hi,hp⟩

theorem critical_orbit {F : ℂ → ℂ} (d : Realized h S₀ a m R H F)
    (hr : 2 ≤ R) (hh : 3 ≤ H) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) m criticalValue (F 2) := by
  have he : (1:ℂ) ∈ box (R-1) H := by simp [box];constructor <;> linarith
  simpa only [d.1,one_add_one_eq_two] using d.2.2.2 _ he

end LeanLibrary.CriticalChartBox
