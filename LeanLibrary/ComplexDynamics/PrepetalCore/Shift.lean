module

public import LeanLibrary.ComplexDynamics.PrepetalCollar.Result

/-! Persistence of the second inverse on the compact core. -/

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

def next (z : ℂ) := z+1
def nextAt (Y : ℕ → ℂ → ℂ) := fun i => Y i ∘ next

theorem interior_next (hz : z ∈ target) : next z ∈ interior target := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : 1 < (next z).re := by
    change 1 ≤ z.re at hz
    rw [next,add_re,one_re];linarith
  exact (continuous_re.continuousAt.eventually (lt_mem_nhds hh)).mono fun _ ht => ht.le

theorem analytic_next : AnalyticAt ℂ next z :=
  analyticAt_id.add analyticAt_const

theorem motion_of_projection
    (h : ∀ᶠ i in atTop, Lift s (band (M i)) (U₁ i) (Z₁ i))
    (ht : Tendsto M atTop atTop)
    (hu : Lift s target u Z)
    (hm : ∀ z ∈ interior target, Moves Z₁ Z z)
    (hz : z ∈ interior target) : Moves U₁ u z := by
  have ha : AnalyticAt ℂ (liftPoint s) (Z z) := by
    change AnalyticAt ℂ (fun t => criticalValue * Complex.exp (ChildLift.factor s * t)) (Z z)
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
  have he := (AnalyticMotion.stationary ha).comp (hm _ hz)
  refine he.congr ?_ ?_
  · have hh : ∀ᶠ y in 𝓝 z, y.re < z.re+1 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [point_limit.eventually (mem_interior_iff_mem_nhds.mp hz),
      point_limit.eventually hh,index_limit.eventually (ht.eventually
        (eventually_ge_atTop (z.re+1))),index_limit.eventually h] with p ha' hb hc hd
    exact (hd.projects _ ⟨ha',hb.le.trans hc⟩).symm
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with t ht' using (hu.projects _ ht').symm

/-- Only use local inverse branches over the postcritical shift.
Regularity of the high inverse follows from the parametrization. -/
theorem derivative (hf : AnalyticAt ℂ f (η z)) (ha : AnalyticAt ℂ η z)
    (ht : ∀ᶠ w in 𝓝 z, f (η w) = u (next w))
    (hu : Reference h u) (hz : z ∈ target) : deriv f (η z) ≠ 0 := by
  have hh : (f ∘ η) =ᶠ[𝓝 z] u ∘ next := ht
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (analytic_next.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (interior_next hz)))
  have d : CriticalTransit.Disk (u ∘ next) z r := by
    refine ⟨hr,fun t h₁ => (hu.analytic _ (hb h₁)).comp analytic_next,?_⟩
    intro x hx y hy he
    exact add_right_cancel (hu.injective (hb hx) (hb hy) he)
  have hd := d.regular
  rw [← hh.deriv_eq,deriv_comp _ hf.differentiableAt ha.differentiableAt] at hd
  exact left_ne_zero_of_mul hd

end LeanLibrary.PrepetalCore
