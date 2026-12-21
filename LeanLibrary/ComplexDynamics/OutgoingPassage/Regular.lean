module

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Moving

/-! OutgoingPassage — Regular. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}

theorem slice_open (C : ℝ) (j : ℕ) : IsOpen (sliceAt C j) :=
  (isOpen_lt continuous_const continuous_re).inter (outlet_open C)

theorem slice_connected (C : ℝ) (j : ℕ) : IsPreconnected (sliceAt C j) :=
  ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected

theorem slice_room (hw : w ∈ outlet C) : ∃ j, w ∈ sliceAt C j ∧ w-1 ∈ sliceAt C j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (C-w.re)
  have hc : w.re < C := hw
  refine ⟨j,⟨by linarith,hc⟩,?_⟩
  simp only [sliceAt,mem_ofPred_eq,sub_re,one_re]
  constructor <;> linarith

theorem Moving.near (d : Moving F X a₀ M h U C H n) (j : ℕ) :
    ∀ᶠ i in atTop, AnalyticOnNhd ℂ (OutletSelectionLimit.shifted a₀ X i) (sliceAt C j) ∧
      ∀ z ∈ sliceAt C j, OutletSelectionLimit.shifted a₀ X i z ≠ 0 ∧
        ‖OutletSelectionLimit.shifted a₀ X i z‖ ≤ 2/5 := by
  filter_upwards [d.frames,d.range.slices j] with i hi he
  obtain ⟨hc,hu⟩ := hi.data
  refine ⟨hu.analytic.comp (fun z _ => analyticAt_id.add analyticAt_const) he,
    fun z hz => ⟨(hu.avoids (he hz)).1,?_⟩⟩
  have hh := hu.small _ (he hz)
  rw [norm_mul] at hh
  have hl := (window_bounds hc.window_mem).2.1
  unfold OutletSelectionLimit.shifted
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (X i (z+(a₀ i)⁻¹)))]

theorem Moving.motion (d : Moving F X a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ X) g C) (hw : w ∈ outlet C) :
    Moves (OutletSelectionLimit.shifted a₀ X) g w := by
  obtain ⟨j,hj,_⟩ := slice_room hw
  have he : sliceAt C j ⊆ outlet C := fun _ hz => hz.2
  exact of_domain (slice_open C j) hj (b.regular.mono he)
    ((d.near j).mono (fun _ hi => hi.1)) (b.local_limit.mono he)

theorem Moving.omits (d : Moving F X a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ X) g C) (hg : Chart g C)
    (hw : w ∈ outlet C) : g w ≠ 0 ∧ ‖g w‖ ≤ 2/5 := by
  obtain ⟨j,hj,hj'⟩ := slice_room hw
  have he : sliceAt C j ⊆ outlet C := fun _ hz => hz.2
  have ht := b.local_limit.mono he
  have hh := d.near j
  refine ⟨TauCeti.hurwitz_forall_ne (slice_open C j) (slice_connected C j)
    (hh.mono (fun _ hi => hi.1.differentiableOn)) ht
    (hh.mono (fun _ hi _ hz => (hi.2 _ hz).1)).frequently ?_ w hj,
    le_of_tendsto (ht.tendsto_at hj).norm (hh.mono fun _ hi => (hi.2 w hj).2)⟩
  intro hc
  have hz := hg.injective hw (he hj') ((hc _ hj).trans (hc _ hj').symm)
  exact one_ne_zero (show (1:ℂ) = 0 from sub_eq_self.mp hz.symm)

end LeanLibrary.OutgoingPassage
