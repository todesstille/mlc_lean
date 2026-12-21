module

public import LeanLibrary.ComplexDynamics.BandTail.Tail

/-! BandTail — Signed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandTail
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

theorem signed_tail (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (hv : v ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector v) (hi : Sign i) (hw : 3 ≤ μ)
    (hr : 0 < r) (ht : 120*‖v‖ ≤ r)
    (hz : z ∈ endSet (start (ConicalTravel.threshold d) r) (|v⁻¹.re|-C+1-1-trim r)) :
    ‖surface T h V v i (PrepetalCore.next z)‖ < r := by
  obtain ⟨hb',hl,hh⟩ := late hz
  unfold surface
  split_ifs with hp
  · have hp' : 0 ≤ v⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hp'] at hb'
    exact tail (wide_calibrated e hb hv hf.1 (by simpa [abs_of_pos hp] using hf.2) hi hw)
      hr ht hb' hl hh
  have hn : v⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hn,← SignedOrbit.mirror_reciprocal] at hb'
  have hv₁ : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
  have hv₂ : angleMirror v ≠ 0 := by simp [angleMirror,hf.1]
  have hv₃ : |(angleMirror v).im| ≤ (angleMirror v).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have he := tail (wide_calibrated e (mirror_based hb) hv₁ hv₂ hv₃ hi hw) hr
    (by simpa [angleMirror] using ht) (conj_band hb') (by simpa using hl)
    (by simpa [PrepetalCollar.scale] using hh)
  simpa [mirror,SignedFamily.opposite] using he

def tol (H A r : ℝ) := floorSize A (H + margin r)

def outer (H A r R : ℝ) := max R (start H (tol H A r))

theorem restrict {r : ℝ} (hz : z ∈ endSet (outer H K r R) (P-1-trim (tol H K r))) :
    z ∈ endSet R (P-1) ∧ z ∈ endSet (start H (tol H K r)) (P-1-trim (tol H K r)) := by
  have ht := le_max_left R (start H (tol H K r))
  have hh : outer H K r R ≤ PrepetalCollar.scale z := hz.2
  exact ⟨⟨⟨hz.1.1,by linarith [hz.1.2,trim_pos (tol H K r)]⟩,ht.trans hh⟩,
    hz.1,(le_max_right ..).trans hh⟩

end LeanLibrary.BandTail
