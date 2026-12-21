module

public import LeanLibrary.ComplexDynamics.PrepetalShift.Shift

/-! PrepetalShift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalShift
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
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


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

/-- The example is nonvacuous. Both target fibers exist in the actual
quadratic dynamics, but no choice of inverse steps from the indicated
second sheet over w+m+1 lands over w at the required time. This does
not rule out continuation by other means, or disprove Proposition 4.14. -/
theorem quadratic_obstruction (c : NormalizedTransit.Normalized Qzero a B U)
    (hw : w ∈ band B) (hr : w+↑(m+1 : ℕ) ∈ band B) (n : ℕ) :
    let F := twist Qzero (turn a)
    let y := U w
    let u := U (w+m)
    let t := U (w+↑(m+1 : ℕ))
    (∃ x, F^[n+1] x = y) ∧ (∃ z, F^[n] z = other a u) ∧
    ∀ z, F^[n] z = other a u →
      F^[n+1] z = t ∧ F^[n] z ≠ u ∧ ¬ ∃ x, F^[n+1] x = y ∧ F^[m+1] x = z := by
  have hm : w+m ∈ band B := by
    change 1 ≤ w.re ∧ w.re ≤ B at hw
    change 1 ≤ (w+↑(m+1 : ℕ)).re ∧ (w+↑(m+1 : ℕ)).re ≤ B at hr
    change 1 ≤ (w+m).re ∧ (w+m).re ≤ B
    simp only [add_re,natCast_re,Nat.cast_add,Nat.cast_one,one_re] at hr ⊢
    constructor <;> linarith [(show 0 ≤ (m:ℝ) by positivity)]
  have he := (travel_band c (V := univ) (fun _ _ => mem_univ _) hw hm (n := m) rfl).endpoint
  have hu := distinct (c.small _ hm)
  refine ⟨(onto a).iterate (n+1) _,(onto a).iterate n _,fun z hz => ⟨?_,fun h => hu (hz.symm.trans h),?_⟩⟩
  · rw [iterate_succ_apply',hz,alternate]
    apply (c.abel _ hm _ hr).mpr
    push_cast
    ring
  exact impossible (fun h => hu (hz.symm.trans (h.trans he)))

end LeanLibrary.PrepetalShift
