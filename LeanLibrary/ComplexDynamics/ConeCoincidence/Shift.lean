module

public import LeanLibrary.ComplexDynamics.ChildChord.Result

/-! Local shift records and the deck obstruction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConeCoincidence
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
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

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

theorem projected_shift (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (hx : closedBall x (2*(k.natAbs:ℝ)+2) ⊆ theta a D) :
    ∃ z ∈ theta a D, ‖z-x‖ ≤ 2*(k.natAbs:ℝ) ∧
      Shift h a k (tau a (fixedPt h a) x) (tau a (fixedPt h a) z) := by
  rcases le_total 0 k with hk|hk
  · obtain ⟨z,hz,he⟩ := ConicalTravel.advance p _ hx
    refine ⟨z,by rw [← hz.end_eq]; exact hz.stays _ le_rfl,he,?_⟩
    simpa only [Int.natAbs_of_nonneg hk] using of_trip (project_flight p hv hz)
  obtain ⟨z,hz,he⟩ := HighTransit.backtrack p _ hx
  refine ⟨z,hz.stays 0 (Nat.zero_le _),?_,?_⟩
  · have hh := norm_sub_le (z-(x-k.natAbs)) (k.natAbs:ℂ)
    rw [show z-(x-k.natAbs)-k.natAbs = z-x by ring,Complex.norm_natCast] at hh
    linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  simpa only [Int.natCast_natAbs,abs_of_nonpos hk,neg_neg] using (of_trip (project_flight p hv hz)).symm

theorem deck_bound (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (hx : closedBall x (2*(k.natAbs:ℝ)+2) ⊆ theta a D) (hy : y ∈ theta a D)
    (hs : Shift h a k (tau a (fixedPt h a) x) (tau a (fixedPt h a) y)) :
    |(x-y).im| ≤ |(x-y).re| + 4*(k.natAbs:ℝ) := by
  obtain ⟨z,hz,he,ht⟩ := projected_shift p hv hx
  obtain ⟨n,hn⟩ := (CylinderProjection.deck p.range.sector.1 p.distinct
    (p.lift.inputs hz) (p.lift.inputs hy)).mp (ht.unique hs p.control.input)
  have hc := p.range.sector.pole_slope n
  rw [← sub_eq_iff_eq_add' |>.mpr hn] at hc
  have ha := abs_le.mp ((abs_im_le_norm _).trans he)
  have hb := (abs_re_le_norm _).trans he
  have hr := abs_sub (z-x).re (-(x-y).re)
  rw [sub_neg_eq_add,abs_neg,← add_re,sub_add_sub_cancel] at hr
  simp only [sub_im,sub_re] at *
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]

end LeanLibrary.ConeCoincidence
