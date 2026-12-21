module

public import LeanLibrary.ComplexDynamics.HornExterior.Window

/-! HornExterior — Start. -/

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

variable {m₀ : ℕ → ℕ} {E₀ : ℂ → ℂ}

structure Starts (s : ℂ) (F U : ℂ → ℂ) (S : Set ℂ) (n : ℕ) (B r K : ℝ)
    (E₀ : ℂ → ℂ) : Prop where
  disk : Disk E₀ 0 r
  access : ∀ z ∈ ball (0:ℂ) r, ∃ w ∈ interior (band B), B-K ≤ w.re ∧
    liftPoint s w = E₀ z ∧ follows F S n (U w) ∧ F^[n] (U w) = z

theorem starts (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (d : Reference h U) (r : Repeller h g (1-C)) (hx : Root h g V (1-C) t n x)
    (hc : Tendsto (offset m₀ a₀) atTop (𝓝 t)) (hs : Sign s)
    (hg : Tendsto (fun i => (a₀ i)⁻¹.re) atTop atTop)
    (hu : ∀ w ∈ outlet (1-C), Moves (OutletSelectionLimit.shifted a₀ U₀) g w) :
    ∃ u E K, u 0 = x ∧ LeanLibrary.MultiplierRegularity.Coordinate (gate h g t n) x u ∧
      Moves E (liftPoint s ∘ u) 0 ∧
      ∃ δ > 0, ∀ᶠ i in atTop, Starts s (F₀ i) (U₀ i) (Ω i) n
        (width a₀ C i) δ K (E i) := by
  let K := 2-C-(x+t-n).re
  have ha : ∀ᶠ p in AnalyticMotion.along x,
      width a₀ C p.1-K ≤ (p.2+(m₀ p.1:ℂ)-n).re := by
    have hh : Tendsto (fun p : ℕ × ℂ => (p.2+offset m₀ a₀ p.1-n).re)
        (AnalyticMotion.along x) (𝓝 (x+t-n).re) :=
      continuous_re.continuousAt.tendsto.comp
        ((AnalyticMotion.point_limit.add (hc.comp AnalyticMotion.index_limit)).sub_const _)
    filter_upwards [hh.eventually (lt_mem_nhds (show (x+t-n).re-1 < (x+t-n).re by linarith))] with p hp
    simp only [HornEntrance.offset,sub_re,add_re] at hp
    simp only [width,K,sub_re,add_re]
    linarith
  have hm := hx.motion b hc hu
  obtain ⟨u,hux,hcoord,hE,δ,hδ,he⟩ := inverse_at_zero hs hm.1
    (hx.regular b d r) hx.hit
    (P₀ := fun i y => y+(m₀ i:ℂ)-n ∈ interior (band (width a₀ C i)) ∧
      width a₀ C i-K ≤ (y+(m₀ i:ℂ)-n).re ∧
      follows (F₀ i) (Ω i) n (U₀ i (y+(m₀ i:ℂ)-n)))
    ((band_start hx.start hc hg).and (ha.and hm.2))
  refine ⟨u,_,K,hux,hcoord,hE,δ,hδ,?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.1,fun z hz => ?_⟩
  obtain ⟨hy,hb,hl,hf⟩ := hi.2 z hz
  refine ⟨_,hb,hl,?_,hf,hy⟩
  have hv := PhysicalBand.translated hs (pick (gates F₀ U₀ m₀ n) u (fun _ => id) i z)
    ((m₀ i:ℤ)-n)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← add_sub_assoc] at hv
  exact hv

end LeanLibrary.HornExterior
