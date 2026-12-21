module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Polynomial

/-! Pre-petals via the marked penultimate value (Kapiamba, 3.10, 4.1 and 4.14). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedHorn
open LeanLibrary.HornAssembly
open LeanLibrary.HornExterior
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

variable {m₀ : ℕ → ℕ} {E₀ : ℂ → ℂ} {A₀ : ℝ} {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ}

def clip (A : Set ℂ) (K : ℝ) : Set ℂ := A ∩ {z | K < |z.im|}

theorem clip_open (ha : IsOpen A) : IsOpen (clip A K) :=
  ha.inter (isOpen_lt continuous_const continuous_im.abs)

theorem subchart (c : Chart g A) (hv : IsOpen V) (hi : V ⊆ A) :
    Chart g V := ⟨hv,c.analytic.mono hi,c.injective.mono hi⟩

theorem clip_chart (c : Chart g A) (K : ℝ) : Chart g (clip A K) :=
  subchart c (clip_open c.domain) inter_subset_left

/-- After the inverse disk has been chosen, one fixed cut works on all
remaining tubes. No shrinking of the disk with the index is required. -/
theorem prepare (h : Boundary S₁ X b) (hr : 0 < r)
    (hj : ∀ᶠ i in atTop, Solves (F₀ i) (G₀ i) (D₀ i) (S₁ i) (X i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      Last (F₀ i) (G₀ i) (X i) (D₀ i) (clip (S₁ i) K) b r := by
  obtain ⟨T,ht⟩ := h r hr
  refine ⟨max 0 T,le_max_left ..,?_⟩
  filter_upwards [ht,hj] with i hi hp
  refine ⟨⟨hp.analytic.mono inter_subset_left,hp.domain.mono_left inter_subset_left,
    hp.solves.mono inter_subset_left⟩,fun z hz => hi z hz.1 ?_⟩
  exact (le_max_right ..).trans (le_of_lt hz.2)

theorem exp_floor (hs : Sign s) (hz : |z.im| ≤ K) :
    ‖criticalValue‖ * Real.exp (-(2*Real.pi*K)) ≤ ‖liftPoint s z‖ := by
  have ht := (ChildSlope.signs hs z).2
  change _ ≤ ‖criticalValue*Complex.exp (ChildLift.factor s * z)‖
  rw [norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith [neg_le_abs (ChildLift.factor s * z).re,
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*Real.pi by positivity)]

/-- The selected branch at the next level approaches its boundary mark
even on moving domains, provided the logarithms land in the selected tube. -/
theorem Boundary.lift (hx : Boundary S₁ X b) (he : Joint E₁ b x)
    (hs : Sign s) (hy : Boundary D₀ Y₁ 0)
    (hZ : ∀ᶠ i in atTop, MapsTo (Z₁ i) (D₀ i) (S₁ i) ∧
      EqOn (liftPoint s ∘ Z₁ i) (Y₁ i) (D₀ i)) :
    Boundary D₀ (fun i => (E₁ i ∘ X i) ∘ Z₁ i) x := by
  intro ε hε
  obtain ⟨K,hK⟩ := hx.comp he ε hε
  obtain ⟨T,hT⟩ := hy _ (mul_pos (norm_pos_iff.mpr (by norm_num [criticalValue] :
    criticalValue ≠ 0)) (Real.exp_pos (-(2*Real.pi*K))))
  refine ⟨T,?_⟩
  filter_upwards [hK,hT,hZ] with i hk ht h z hz hh
  apply hk _ (h.1 hz)
  have hc := ht z hz hh
  rw [mem_ball,dist_zero_right,← h.2 hz,comp_apply] at hc
  exact le_of_not_gt fun hu => (exp_floor hs hu.le).not_gt hc

/-- Uniform radial limit on the next tower cone, inherited from the
preceding branch, with no q-th iterate at the boundary mark. -/
theorem inherit_cone (hx : Boundary S₁ X b) (he : Joint E₁ b x)
    (hs : Sign s)
    (q : Series F₀ Ω a₀ i k₀ M M₁ R H G₀ U₀ U₁ Y₁ Y₀)
    (ha : Tendsto a₀ atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, ∀ z ∈ D₀ i, |z.re| ≤ A₀ + |z.im|/64)
    (hZ : ∀ᶠ i in atTop, MapsTo (Z₁ i) (D₀ i) (S₁ i) ∧
      EqOn (liftPoint s ∘ Z₁ i) (sheetAt F₀ a₀ G₀ U₀ H i) (D₀ i)) :
    Boundary D₀ (fun i => (E₁ i ∘ X i) ∘ Z₁ i) x :=
  hx.lift he hs (Boundary.zero q ha hn) hZ

end LeanLibrary.MarkedHorn
