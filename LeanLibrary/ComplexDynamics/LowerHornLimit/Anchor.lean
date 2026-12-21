module

public import LeanLibrary.ComplexDynamics.LowerHornLimit.Limits

/-! LowerHornLimit — Anchor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornLimit
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornClock LeanLibrary.TransportWinding
open LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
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

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}
variable {A₀ : ℕ → Set ℂ} {c : ℂ}
variable {p q : ℕ → ℂ}

def lowerPoint (H : ℝ) : ℂ := 3/2 - (H+1:ℝ)*I

theorem lower_mem (H : ℝ) : lowerPoint H ∈ LowerHornClock.lower H ∧
    lowerPoint H ∈ interior target := by
  constructor
  · constructor
    · norm_num [band,target,lowerPoint]
    · change (lowerPoint H).im ≤ -H
      simp only [lowerPoint,sub_im,mul_im,I_re,I_im,ofReal_im,ofReal_re]
      norm_num
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
    (by norm_num [lowerPoint] : 1 < (lowerPoint H).re))] with z hz
  exact le_of_lt hz

theorem outgoing_log (d : Moving F G₀ a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ G₀) g C) (hg : Chart g C)
    (hs : Sign s) (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i))
    (hw : w ∈ LowerHornClock.lower H) (hu : Tendsto (fun i => G₀ i w) atTop (𝓝 (U w)))
    (hz : Tendsto (fun i => X i w) atTop (𝓝 c)) (hl : n ≤ l) (hc : 2+231*(n:ℝ)-l < C) :
    ∃ Z x, Reading (OutletSelectionLimit.shifted a₀ X) g Z s (outlet C) ∧ x ∈ outlet C ∧
      x ∈ tube n l w ∧ OutgoingRigidity.follows h OutgoingPassage.core l (g x) (U w) ∧
      Z x = c - cost h l (g x) / ChildLift.factor s := by
  obtain ⟨p,hp⟩ := visits d hL hw hl
  have hh := tube_small (w := w) hw.1 hl hc
  obtain ⟨x,hx,ht,hf⟩ := location d b hg hp hu hh
  have ha := read_visit d b hg hp hs hz (hh hx) ht
  obtain ⟨Z,hZ,he⟩ := MovingHornLog.outgoing d b hg hs hL (hh hx) ht ha
  exact ⟨Z,x,hZ,hh hx,hx,hf,he⟩

end LeanLibrary.LowerHornLimit
