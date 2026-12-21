module

public import LeanLibrary.ComplexDynamics.BandTail.Result

/-! Analytic extension of the partial horn through the selected tube. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornExterior
open LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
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

variable {E₀ : ℂ → ℂ}

def zone (E₀ g : ℂ → ℂ) (A : Set ℂ) (r : ℝ) :=
  E₀ '' (ball (0:ℂ) r ∩ g '' A)

def horn (s : ℂ) (E₀ g : ℂ → ℂ) (A : Set ℂ) (r : ℝ) :=
  readOn s g A ∘ invFunOn E₀ (ball 0 r)

theorem at_output (hE : Disk E₀ 0 r) (hz : z ∈ ball (0:ℂ) r) :
    horn s E₀ g A r (E₀ z) = readOn s g A z := by
  rw [horn,comp_apply,hE.injective.leftInvOn_invFunOn hz]

theorem zone_open (hE : Disk E₀ 0 r) (c : ConicalTube.Chart g A) :
    IsOpen (zone E₀ g A r) := by
  have aux {f : ℂ → ℂ} {D : Set ℂ} (b : ConicalTube.Chart f D)
      {S : Set ℂ} (hi : S ⊆ D) (ho : IsOpen S) : IsOpen (f '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hh := b.inverse (hi hx)
    have h₁ := b.injective.leftInvOn_invFunOn (hi hx)
    have ht := hh.1.continuousAt.eventually (show S ∈ 𝓝 (invFunOn f D (f x)) by
      rw [h₁];exact ho.mem_nhds hx)
    filter_upwards [ht,hh.2] with z hz hz' using ⟨_,hz,hz'.2⟩
  exact aux ⟨isOpen_ball,hE.analytic,hE.injective⟩ inter_subset_left
    (isOpen_ball.inter (aux c Subset.rfl c.domain))

theorem horn_analytic (hE : Disk E₀ 0 r) (c : ConicalTube.Chart g A) :
    AnalyticOnNhd ℂ (horn s E₀ g A r) (zone E₀ g A r) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh : ConicalTube.Chart E₀ (ball 0 r) := ⟨isOpen_ball,hE.analytic,hE.injective⟩
  have hx' := hx.2
  rw [← hE.injective.leftInvOn_invFunOn hx.1] at hx'
  exact (read_analytic c _ hx').comp (hh.inverse hx.1).1

theorem on_tail (q : Exit s P R Y f g A) (hf : AnalyticOnNhd ℂ f (band P))
    (hE : Disk E₀ 0 r) (hi : V ⊆ endSet R (P-1))
    (ht : MapsTo (f ∘ PrepetalCore.next) V (ball (0:ℂ) r)) :
    Solves (horn s E₀ g A r) (Y ∘ PrepetalCore.next) (zone E₀ g A r) V
      (E₀ ∘ (f ∘ PrepetalCore.next)) := by
  refine ⟨fun z hz => (hE.analytic _ (ht hz)).comp
    ((hf _ (PrepetalCone.step (hi hz).1)).comp (f := PrepetalCore.next) analytic_next),
    fun z hz => ⟨_,⟨ht hz,q.hits (hi hz)⟩,rfl⟩,?_⟩
  exact fun z hz => (at_output hE (ht hz)).trans (q.reading (hi hz))

end LeanLibrary.HornExterior
