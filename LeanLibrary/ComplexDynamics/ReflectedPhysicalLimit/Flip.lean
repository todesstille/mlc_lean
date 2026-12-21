module

public import LeanLibrary.ComplexDynamics.LinkedBand.Result

/-! Orientation and the actual shift of an outgoing coordinate after reflection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedPhysicalLimit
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

def reflect (X : ℕ → ℂ → ℂ) := fun i => mirror (X i)
def orient (a₀ : ℕ → ℂ) := fun i => conj (a₀ i)

theorem twice (X : ℕ → ℂ → ℂ) : reflect (reflect X) = X :=
  funext fun _ => mirror_twice _

theorem flip_shift :
    OutletSelectionLimit.shifted (orient a₀) (reflect Y₀) =
      reflect (OutletSelectionLimit.shifted a₀ Y₀) := by
  funext i z
  simp [OutletSelectionLimit.shifted,reflect,mirror,orient]

theorem flip_comp (f g : ℂ → ℂ) : mirror (f ∘ g) = mirror f ∘ mirror g := by
  funext z
  simp [mirror]

theorem flip_analytic (ha : AnalyticAt ℂ f (conj z)) : AnalyticAt ℂ (mirror f) z := by
  have he := ha.star_star
  change AnalyticAt ℂ (mirror f) (conj (conj z)) at he
  rwa [starRingEnd_self_apply] at he

theorem flip_joint (h : Joint Y₀ (conj z) (f (conj z))) : Joint (reflect Y₀) z (mirror f z) := by
  exact continuous_conj.continuousAt.tendsto.comp
    (h.eval index_limit (continuous_conj.continuousAt.tendsto.comp point_limit))

theorem flip_moves (h : Moves Y₀ f (conj z)) : Moves (reflect Y₀) (mirror f) z := by
  refine ⟨flip_analytic h.analytic,?_,?_⟩
  · have ht : Tendsto (fun p : ℕ × ℂ => (p.1,conj p.2)) (AnalyticMotion.along z)
        (AnalyticMotion.along (conj z)) :=
      index_limit.prodMk (continuous_conj.continuousAt.tendsto.comp point_limit)
    exact (ht.eventually h.regular).mono fun _ hz => flip_analytic hz
  exact (continuous_conj.continuousAt.eventually h.limits).mono fun _ hi => flip_joint hi

theorem flip_cover (hz : z ∈ CriticalUnion.cover H) : conj z ∈ CriticalUnion.cover H := by
  simpa [CriticalUnion.cover,CriticalUnion.middle,CriticalUnion.high,narrow] using hz

theorem flip_target (hz : z ∈ interior target) : conj z ∈ interior target := by
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ u in 𝓝 (conj z), conj u ∈ target :=
    continuous_conj.continuousAt.eventually (by
      rw [starRingEnd_self_apply];exact mem_interior_iff_mem_nhds.mp hz)
  exact he.mono fun u hu => by simpa [target] using hu

theorem flip_ends (h : Ends a₀ Y₀ C f Z W H) :
    Ends (orient a₀) (reflect Y₀) C (mirror f) (mirror Z) (mirror W) H := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨he,hz'⟩ := h.incoming _ (flip_target hz)
    rw [← flip_comp]
    exact ⟨flip_cover he,flip_moves hz'⟩
  · intro z hz
    have hc : conj z ∈ outlet C := by simpa [outlet] using hz
    obtain ⟨he,hz'⟩ := h.outgoing _ hc
    rw [← flip_comp,flip_shift]
    exact ⟨flip_cover he,flip_moves hz'⟩
  rw [← flip_comp,mirror,map_one,h.mark,value_real]

end LeanLibrary.ReflectedPhysicalLimit
