module

public import LeanLibrary.ComplexDynamics.LogarithmicCover.Size

/-! LogarithmicCover — Select. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LogarithmicCover
open LeanLibrary.BandContinuation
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

structure Selection (A H R ε : ℝ) : Prop where
  size : 3 ≤ R
  positive : 0 < ε
  small : ε ≤ allowance
  accuracy : ε*(27+18*(R-1+R)) ≤ 3
  low : ε ≤ floorSize A H/2
  reach : 6/floorSize A H ≤ R

theorem select (A H M : ℝ) : ∃ R ≥ M, ∃ ε, Selection A H R ε := by
  let R := max M (max 3 (6/floorSize A H))
  have hr : 3 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : 6/floorSize A H ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hf := LogarithmicCover.positive A H
  have hh : 0 < 27+18*(R-1+R) := by linarith
  let ε := min allowance (min (floorSize A H/2) (3/(27+18*(R-1+R))))
  have h₀ := allowance_pos
  refine ⟨R,le_max_left _ _,ε,hr,by unfold ε;positivity,min_le_left _ _,?_,
    (min_le_right _ _).trans (min_le_left _ _),he⟩
  exact (le_div_iff₀ hh).mp ((min_le_right _ _).trans (min_le_right _ _))

theorem Selection.localize {A : ℝ} (b : Selection A H R ε)
    (q : Lift s (band P) Y Z) (hc : Decay Y P ε) (hz : z ∈ band P)
    (ht : |(Z z).re| ≤ A + 4*(1/256)*|(Z z).im|) (hh : Z z ∉ high H) :
    z ∈ box R R := by
  have hu := low_bound q hz ht hh
  have hv := mul_le_mul_of_nonneg_right
    (show floorSize A H/2 ≤ ‖Y z‖-ε by linarith [b.low]) (by positivity : 0 ≤ 1+‖z‖)
  have he : ‖z‖ ≤ 6/floorSize A H := by
    rw [le_div_iff₀ (LogarithmicCover.positive A H)]
    linarith [hc z hz,LogarithmicCover.positive A H]
  exact ⟨hz.1,(Complex.re_le_norm z).trans (he.trans b.reach),
    (abs_im_le_norm z).trans (he.trans b.reach)⟩

theorem covered {A : ℝ} (b : Selection A H R ε) (q : Lift s (band P) Y Z)
    (hc : Decay Y P ε) (ht : ∀ z ∈ band P, |(Z z).re| ≤ A + 4*(1/256)*|(Z z).im|)
    (hn : ∀ z ∈ box R R, narrow (Z z)) :
    MapsTo Z (band P) (cover H) := by
  intro z hz
  by_cases hh : Z z ∈ high H
  · exact .inr hh
  exact .inl (hn z (b.localize q hc hz (ht z hz) hh))

end LeanLibrary.LogarithmicCover
