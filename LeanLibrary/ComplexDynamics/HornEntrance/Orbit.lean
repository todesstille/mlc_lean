module

public import LeanLibrary.ComplexDynamics.PrepetalTube.Result

/-! A regular finite passage through zero on the outgoing side. -/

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

/-- The embedding in a moving domain can be inverted before following
a fixed number of outgoing steps. -/
theorem actual (b : BranchTransport.Family h V criticalValue F₀ X Ω) (hx : x ∈ V) :
    Moves F₀ h x ∧ ∀ᶠ p in AnalyticMotion.along x, p.2 ∈ Ω p.1 := by
  obtain ⟨hm,he⟩ := SelectedInverse.solve (u := id) (z := x) (b.changes _ hx)
    (by simp) continuousAt_id (AnalyticMotion.stationary analyticAt_id)
    (Eventually.of_forall fun _ => rfl)
  have hc := hm.maps (b.domain.mem_nhds hx)
  constructor
  · apply ((AnalyticMotion.stationary (b.analytic _ hx)).comp hm).replace
    filter_upwards [hc,he] with p hp hv
    have hh := (b.conjugate p.1 _ hp).2
    rw [hv.1] at hh
    exact hh
  filter_upwards [hc,he] with p hp hv
  have hh := (b.conjugate p.1 _ hp).1
  rw [hv.1] at hh
  exact hh

def follows (h : ℂ → ℂ) (V : Set ℂ) (n : ℕ) (x : ℂ) :=
  ∀ j < n, h^[j] x ∈ V

theorem actual_iterate (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (hx : follows h V n x) :
    Moves (fun i => (F₀ i)^[n]) (h^[n]) x ∧
      ∀ᶠ p in AnalyticMotion.along x, follows (F₀ p.1) (Ω p.1) n p.2 := by
  induction n with
  | zero =>
    exact ⟨AnalyticMotion.stationary analyticAt_id,Eventually.of_forall fun _ j hj => by omega⟩
  | succ n ih =>
    obtain ⟨hm,he⟩ := ih (fun j hj => hx j (by omega))
    obtain ⟨ht,hv⟩ := actual b (hx n (by omega))
    constructor
    · simpa only [iterate_succ'] using ht.comp hm
    filter_upwards [he,hm.limit.pair.eventually hv] with p hp hv j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h'
    · exact hv
    exact hp _ h'

theorem critical_avoids (d : Reference h U) (n : ℕ) : h^[n] criticalValue ≠ 0 := by
  have he (m : ℕ) : h^[m] criticalValue = U (1+m) ∧ (1+(m:ℂ)) ∈ target := by
    induction m with
    | zero => simpa using And.intro d.marked.symm AttractingSector.one_mem
    | succ m ih =>
      rw [iterate_succ_apply',ih.1,d.add _ ih.2,Nat.cast_succ,← add_assoc]
      exact ⟨rfl,shift_target ih.2⟩
  rw [(he n).1]
  exact (d.small _ (he n).2).1

theorem regular_zero (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (d : Reference h U) (hx : follows h V n x) (he : h^[n] x = 0) :
    deriv (h^[n]) x ≠ 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hv : x ∈ V := hx 0 (Nat.zero_lt_succ _)
    have hm : follows h V n (h x) := fun j hj => by
      rw [← iterate_succ_apply];exact hx _ (Nat.succ_lt_succ hj)
    rw [iterate_succ_apply] at he
    have hr : deriv h x ≠ 0 := by
      intro ht
      rw [(b.critical _ hv ht).1] at he
      exact critical_avoids d _ he
    rw [iterate_succ,deriv_comp _ (actual_iterate b hm).1.analytic.differentiableAt
      (b.analytic _ hv).differentiableAt]
    exact mul_ne_zero (ih hm he) hr

end LeanLibrary.HornEntrance
