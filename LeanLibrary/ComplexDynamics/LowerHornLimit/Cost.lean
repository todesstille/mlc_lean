module

public import LeanLibrary.ComplexDynamics.MovingHornLog.Result

/-! Move the sum of step logarithms along a finite return in the lower overlap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornLimit
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornClock LeanLibrary.TransportWinding
open LeanLibrary.OutgoingPassage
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
variable {A₀ : ℕ → Set ℂ} {c : ℂ}
variable {p q : ℕ → ℂ}

def cost (h : ℂ → ℂ) (l : ℕ) (x : ℂ) :=
  ∑ j ∈ Finset.range l, Complex.log (slopeMap h (h^[j] x))

theorem core_slit (hh : h ∈ baseClass) (hx : x ∈ OutgoingPassage.core) : slopeMap h x ∈ Complex.slitPlane := by
  have hn := mem_closedBall_zero_iff.mp hx
  have hs := (ParabolicInfinity.slope_close hh (z := x) (by
    linarith [norm_nonneg x])).1
  have ht := (abs_re_le_norm _).trans hs
  rw [sub_re,one_re] at ht
  unfold QuantitativeInverse.radius at hn
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_le.mp ht).1]))

theorem step (hi : ∀ᶠ i in atTop, Input (F i) (a₀ i)) (hh : h ∈ baseClass)
    (hu : Tendsto p atTop (𝓝 x)) (hv : Tendsto (fun i => OutgoingPassage.changes F a₀ i (p i)) atTop (𝓝 (h x)))
    (hx : x ∈ OutgoingPassage.core) (hn : x ≠ 0) :
    Tendsto (fun i => Complex.log (multiplierAt (F i) (turn (a₀ i)) (p i))) atTop
      (𝓝 (Complex.log (slopeMap h x))) := by
  apply Tendsto.clog _ (core_slit hh hx)
  have he := hv.div hu hn
  rw [← slope_product (base_data hh) x,mul_div_cancel_left₀ _ hn] at he
  apply he.congr'
  filter_upwards [hi,hu.eventually_ne hn] with i h₁ h₂
  rw [Pi.div_apply,OutgoingPassage.changes,← multiple h₁.base,mul_div_cancel_left₀ _ h₂]

theorem travel_limit (d : Moving F G₀ a₀ M h U C H n)
    (hp : Tendsto p atTop (𝓝 x)) (hx : x ≠ 0)
    (hc : ∀ᶠ i in atTop, OutgoingRigidity.follows (OutgoingPassage.changes F a₀ i) OutgoingPassage.core l (p i) (q i)) :
    Tendsto (fun i => travelLog (F i) (a₀ i) l (p i)) atTop (𝓝 (cost h l x)) := by
  have hu := OutgoingTrace.iterates isClosed_closedBall d.physical hc hp
  have hv (j : ℕ) (hj : j ≤ l) : h^[j] x ≠ 0 := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [iterate_succ_apply']
      intro he
      have h₀ : (0:ℂ) ∈ OutgoingPassage.core :=
        mem_closedBall_self (by norm_num [QuantitativeInverse.radius])
      exact ih (by omega) ((TwistedDomains.univalent_base d.base).mono core_small
        (hu j (by omega)).2 h₀ (he.trans (base_data d.base).zero.symm))
  unfold cost travelLog
  apply tendsto_finsetSum
  intro j hj
  have hm := Finset.mem_range.mp hj
  have ht := (hu j hm.le)
  have hh := (hu (j+1) hm).1
  simp only [iterate_succ_apply'] at hh
  exact step (d.frames.mono fun _ he => he.data.1) d.base ht.1 hh ht.2 (hv _ hm.le)

end LeanLibrary.LowerHornLimit
