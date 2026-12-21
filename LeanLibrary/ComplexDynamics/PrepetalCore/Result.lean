module

public import LeanLibrary.ComplexDynamics.PrepetalCore.Model

/-! PrepetalCore — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCore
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

theorem model_of_mark (hu : Reference h u)
    (ha : AnalyticOnNhd ℂ η target)
    (he : ∀ z ∈ target, f (η z) = u (next z))
    (ho : ∀ z ∈ target, f (u z) = u (next z))
    (hne : η 1 ≠ u 1)
    (hm : ∀ z ∈ target, Moves F₁ f (η z))
    (hd : ∀ z ∈ target, ∀ᶠ p in AnalyticMotion.along (η z), p.2 ∈ D₀ p.1) :
    Model F₁ D₀ f η u := by
  have hc := target_convex.isPreconnected
  have hn : target.Nontrivial := ⟨1,AttractingSector.one_mem,2,by norm_num [target],by norm_num⟩
  have ht (z) (hz : z ∈ target) : ∀ᶠ t in 𝓝 z, f (η t) = u (next t) := by
    have hh := ((hm z hz).analytic.comp (ha z hz)).frequently_eq_iff_eventually_eq
      ((hu.analytic _ (shift_target hz)).comp (f := next) (x := z) analytic_next)
    exact hh.mp ((accPt_iff_frequently_nhdsNE.mp
      (hc.preperfect_of_nontrivial hn z hz)).mono fun _ hb => he _ hb)
  refine ⟨ha,ht,?_,hm,hd⟩
  intro z hz h
  have h₀ := derivative (hm _ hz).analytic (ha _ hz) (ht _ hz) hu hz
  obtain ⟨b,_,hl,_⟩ := BranchTransport.first_near (hm _ hz).analytic h₀
  have hb : ∀ᶠ t in 𝓝 z, b (f (u t)) = u t :=
    (hu.analytic _ hz).continuousAt.eventually (by rwa [h] at hl)
  have heq : ∃ᶠ t in 𝓝[≠] z, η t = u t := by
    have h₁ := accPt_iff_frequently_nhdsNE.mp (hc.preperfect_of_nontrivial hn z hz)
    have h₂ := ((ha _ hz).continuousAt.eventually hl).and hb
    exact (h₁.and_eventually (h₂.filter_mono nhdsWithin_le_nhds)).mono fun t hf =>
      hf.2.1.symm.trans ((congrArg b ((he t hf.1).trans (ho t hf.1).symm)).trans hf.2.2)
  exact hne ((ha.eqOn_of_preconnected_of_frequently_eq hu.analytic hc hz heq)
    AttractingSector.one_mem)

def sewn (R : ℝ) (F : ℕ → ℂ → ℂ) (η : ℂ → ℂ) (U₁ Y₁ : ℕ → ℂ → ℂ) :=
  united R F η (nextAt U₁) Y₁

theorem Model.complete (d : Model F₁ D₀ f η u) (hu : Reference h u)
    (hm : ∀ z ∈ interior target, Moves U₁ u z)
    (hr : 2 ≤ R) (hw : Tendsto M atTop atTop)
    (ht : ∀ᶠ i in atTop, Solves (F₁ i) (nextAt U₁ i) (D₀ i) (endSet R (M i)) (Y₁ i))
    (hy : Tendsto (fun i => Y₁ i (pin R)) atTop (𝓝 (η (pin R)))) :
    ∀ᶠ i in atTop, Solves (F₁ i) (nextAt U₁ i) (D₀ i) (band (M i)) (sewn R F₁ η U₁ Y₁ i) ∧
      (∀ z ∈ PrepetalCollar.core R, sewn R F₁ η U₁ Y₁ i =ᶠ[𝓝 z] center F₁ η U₁ i) ∧
      (∀ z ∈ endSet R (M i), sewn R F₁ η U₁ Y₁ i =ᶠ[𝓝 z] Y₁ i) :=
  PrepetalCollar.fill hr hw (fun _ hz => d.regular hu hm (core_iff.mp hz).1)
    (fun _ hz => d.domain _ (core_iff.mp hz).1) ht hy

end LeanLibrary.PrepetalCore
