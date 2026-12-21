module

public import LeanLibrary.ComplexDynamics.MovingHornLog.Data

/-! MovingHornLog — Transfer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingHornLog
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

variable {p : ℕ → ℂ}

structure Anchor (X : ℕ → ℂ → ℂ) (A : Set ℂ) (p : ℕ → ℂ) (x c : ℂ) : Prop where
  inside : x ∈ A
  nearby : ∀ᶠ n in atTop, p n ∈ A
  points : Tendsto p atTop (𝓝 x)
  reading : Tendsto (fun n => X n (p n)) atTop (𝓝 c)

theorem Anchor.limit (b : Anchor X A p x c) (hW : ContinuousOn W A) :
    Tendsto (fun n => W (p n)) atTop (𝓝 (W x)) :=
  (hW _ b.inside).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨b.points,b.nearby⟩)

def branch (s : ℂ) (W : ℂ → ℂ) (x c z : ℂ) := (W z - W x) / ChildLift.factor s + c

theorem Data.transfer (d : Data F X U s A) (b : Anchor X A p x c)
    {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ A) (hc : IsPreconnected K)
    (hp : ∀ᶠ n in atTop, p n ∈ K) (hW : ContinuousOn W A) (he : ∀ z ∈ A, Complex.exp (W z) = U z)
    {y : ℂ} (hy : y ∈ K) {q : ℕ → ℂ} (hq : Tendsto q atTop (𝓝 y))
    (hq' : ∀ᶠ n in atTop, q n ∈ K) :
    Tendsto (fun n => X n (q n)) atTop (𝓝 (branch s W x c y)) := by
  have ht := ((b.limit (W := W) hW))
  have hu : Tendsto (fun n => W (q n)) atTop (𝓝 (W y)) :=
    (hW _ (hi hy)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq,hq'.mono fun _ hz => hi hz⟩)
  have hz := (d.small (hi hy)).1.eval (u := id) tendsto_id hq
  have hz' := (d.small b.inside).1.eval (u := id) tendsto_id b.points
  have hl := (((((hu.sub ht).add hz).sub hz').div_const (ChildLift.factor s)).add b.reading)
  rw [add_zero,sub_zero] at hl
  apply hl.congr'
  filter_upwards [hp,hq',d.compare hk hi hc hW he] with n hn hm hh
  simp only [id_eq]
  rw [← hh _ hm _ hn,mul_div_cancel_left₀ _ (ChildLift.nonzero d.sign),sub_add_cancel]

theorem Data.local_limit (d : Data F X U s A) (b : Anchor X A p x c)
    {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ A) (hc : IsPreconnected K)
    (hp : ∀ᶠ n in atTop, p n ∈ K) (hW : ContinuousOn W A) (he : ∀ z ∈ A, Complex.exp (W z) = U z)
    {y : ℂ} (hy : y ∈ interior K) : Moves X (branch s W x c) y := by
  have ht : ContinuousOn (branch s W x c) (interior K) :=
    (((hW.mono (interior_subset.trans hi)).sub continuousOn_const).div_const _).add continuousOn_const
  have hl := (joint_iff isOpen_interior ht).mp (fun z hz =>
    JointTransit.joint (f := X) (fun q hq => d.transfer b hk hi hc hp hW he (interior_subset hz)
      hq (hq.eventually (mem_interior_iff_mem_nhds.mp hz))))
  have ha := (d.compact K hk hi).mono fun _ hn => hn.2.1
  have hh := hl.differentiableOn (ha.mono fun _ hn => hn.differentiableOn) isOpen_interior
  exact of_domain isOpen_interior hy (hh.analyticOnNhd isOpen_interior) ha hl

end LeanLibrary.MovingHornLog
