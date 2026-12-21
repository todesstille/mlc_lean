module

public import LeanLibrary.ComplexDynamics.ConicalChart.Cone

/-! ConicalChart — Chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalChart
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

theorem Room.regular (d : Room h a U B H) :
    AnalyticOnNhd ℂ (sheet h a U H) (cone H) := by
  intro z hz
  obtain ⟨k,hl,hu⟩ := cut z
  exact (d.visit hz (in_entry hz hl hu)).analytic d.strip

theorem Room.agrees (d : Room h a U B H) (hz : z ∈ LocalShift.entry H) :
    sheet h a U H z = U z := by
  apply Visit.eq d.strip (k := 0)
  rw [Visit,Int.cast_zero,add_zero,neg_zero]
  exact ⟨hz,by simpa using of_trip (h := h) (a := a) (stationary (d.strip.high _ hz))⟩

theorem Room.small (d : Room h a U B H) (hz : z ∈ cone H) :
    sheet h a U H z ∈ localDisk := by
  obtain ⟨k,hl,hu⟩ := cut z
  exact (d.visit hz (in_entry hz hl hu)).2.right

theorem Room.nonzero (d : Room h a U B H) (hb : CriticalInverse.Based h V) (hz : z ∈ cone H) :
    sheet h a U H z ≠ 0 := by
  obtain ⟨k,hl,hu⟩ := cut z
  have ht := in_entry hz hl hu
  exact (d.visit hz ht).2.ne hb d.strip.input (d.strip.normal.avoids (d.strip.inside ht)).1

theorem Room.translate (d : Room h a U B H) (hz : z ∈ cone H) (hw : w ∈ cone H)
    (he : z+(k:ℂ) = w) :
    Shift h a k (sheet h a U H z) (sheet h a U H w) := by
  obtain ⟨i,hl,hu⟩ := cut w
  have ht := in_entry hw hl hu
  have hh : z+((k+i:ℤ):ℂ) = w+i := by rw [← he,Int.cast_add,add_assoc]
  have hx := (d.visit hz (k := k+i) (by rwa [hh])).2
  rw [hh] at hx
  simpa only [neg_neg,add_neg_cancel_right] using hx.symm.trans (d.visit hw ht).2

theorem Room.steps (d : Room h a U B H) (hb : CriticalInverse.Based h V)
    (hz : z ∈ cone H) (hw : z+m ∈ cone H) :
    Travel (twist h (turn a)) (PetalExtension.source V a) m
      (sheet h a U H z) (sheet h a U H (z+m)) :=
  trip_travel hb d.strip.input ((d.translate hz hw (k := m) (by simp)).forward
    d.strip.input rfl) (d.nonzero hb hz)

end LeanLibrary.ConicalChart
