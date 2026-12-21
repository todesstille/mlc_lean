module

public import LeanLibrary.ComplexDynamics.HornEntrance.Orbit

/-! HornEntrance — Gate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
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

variable {m₀ : ℕ → ℕ}

/-- The integer number of iterates at the outgoing end is fixed; the
offset at the input is the full return time. -/
def gate (h g : ℂ → ℂ) (t : ℂ) (n : ℕ) (z : ℂ) := h^[n] (g (z+t-n))

def offset (m₀ : ℕ → ℕ) (a₀ : ℕ → ℂ) (i : ℕ) : ℂ := m₀ i - (a₀ i)⁻¹

def gates (F₀ U₀ : ℕ → ℂ → ℂ) (m₀ : ℕ → ℕ) (n i : ℕ) :=
  gate (F₀ i) (U₀ i) (m₀ i) n

theorem entry_motion (hc : Tendsto (offset m₀ a₀) atTop (𝓝 t))
    (hu : Moves (OutletSelectionLimit.shifted a₀ U₀) g (x+t-n)) :
    Moves (fun i z => U₀ i (z+(m₀ i:ℂ)-n)) (fun z => g (z+t-n)) x := by
  have ha : Moves (fun i _ => offset m₀ a₀ i) (fun _ => t) x :=
    ⟨analyticAt_const,Eventually.of_forall fun _ => analyticAt_const,
      Eventually.of_forall fun _ => hc.comp AnalyticMotion.index_limit⟩
  have hv := ((AnalyticMotion.stationary (analyticAt_id (𝕜 := ℂ) (z := x))).add ha).sub
    (AnalyticMotion.stationary (analyticAt_const (v := (n:ℂ))))
  apply (hu.comp (f := fun z => z+t-n) (x := x) hv).replace
  filter_upwards with p
  simp only [comp_apply,OutletSelectionLimit.shifted,id,offset]
  congr 1
  ring

structure Root (h g : ℂ → ℂ) (V : Set ℂ) (C : ℝ) (t : ℂ) (n : ℕ) (x : ℂ) : Prop where
  start : x+t-n ∈ outlet C
  path : follows h V n (g (x+t-n))
  hit : gate h g t n x = 0

theorem Root.regular (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (d : Reference h U) (r : Repeller h g C) (hx : Root h g V C t n x) :
    deriv (gate h g t n) x ≠ 0 := by
  have hg := r.regular _ hx.start
  have hr := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hg).mp
    ⟨_,(outlet_open _).mem_nhds hx.start,r.injective⟩
  let f := fun z : ℂ => z+t-n
  have hf : HasDerivAt f 1 x := ((hasDerivAt_id' x).add_const t).sub_const _
  have hh := (actual_iterate b hx.path).1.analytic
  have he := (hh.differentiableAt.hasDerivAt.comp x (hg.differentiableAt.hasDerivAt.comp (h := f) x hf)).deriv
  change deriv (h^[n] ∘ (g ∘ f)) x ≠ 0
  rw [he]
  exact mul_ne_zero (regular_zero b d hx.path hx.hit) (mul_ne_zero hr one_ne_zero)

theorem Root.motion (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (hx : Root h g V C t n x) (hc : Tendsto (offset m₀ a₀) atTop (𝓝 t))
    (hu : ∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ U₀) g w) :
    Moves (gates F₀ U₀ m₀ n) (gate h g t n) x ∧
    ∀ᶠ p in AnalyticMotion.along x,
      follows (F₀ p.1) (Ω p.1) n (U₀ p.1 (p.2+(m₀ p.1:ℂ)-n)) := by
  have hm := entry_motion hc (hu _ hx.start)
  have he := actual_iterate b hx.path
  exact ⟨he.1.comp (f := fun z => g (z+t-n)) (x := x) hm,hm.limit.pair.eventually he.2⟩

end LeanLibrary.HornEntrance
