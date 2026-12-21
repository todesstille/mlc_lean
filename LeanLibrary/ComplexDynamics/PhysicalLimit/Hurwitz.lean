module

public import LeanLibrary.ComplexDynamics.ParentContinuation.Result

/-! Both ends of the parent composition, with no compact-containment assumption on the limiting lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalLimit
open LeanLibrary.ParentContinuation LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit
open LeanLibrary.CriticalUnion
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
variable {Y₀ : ℕ → ℂ → ℂ}
variable {D₀ : Set ℂ} {W₀ : ℕ → ℂ → ℂ}

theorem reading_inj (d : Reading X U Z s A) (hu : InjOn U A) :
    InjOn Z A := by
  intro x hx y hy he
  apply hu hx hy
  have hh := d.projects x hx
  rw [he,d.projects _ hy] at hh
  exact ((div_left_inj₀ (by norm_num [criticalValue] : criticalValue ≠ 0)).mp hh).symm

/-- A nonconstant limit cannot hit even a single omitted value at an interior
point. This avoids any assumption of a uniform margin from the sloping edges. -/
theorem retained (d : Reading X U Z s A) (hu : InjOn U A) (hx : x ∈ interior A)
    (hi : ∀ᶠ p in AnalyticMotion.along x, X p.1 p.2 ∈ D₀) : Z x ∈ D₀ := by
  by_contra hn
  obtain ⟨B,hB,hx',he⟩ := AnalyticMotion.unpack (P := fun i z =>
    AnalyticAt ℂ (X i) z ∧ X i z ∈ D₀) ((d.moves x hx).regular.and hi)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((hB.inter isOpen_interior).mem_nhds (show x ∈ B ∩ interior A from ⟨hx',hx⟩))
  have hl := (joint_iff (F := X) isOpen_ball (d.continuous.mono (show ball x r ⊆ A from
    fun _ hz => interior_subset (hb hz).2))).mp
    (fun z hz => (d.moves z (hb hz).2).limit)
  have hc : ¬ ∀ z ∈ ball x r, Z z = Z x := by
    intro ht
    obtain ⟨z,hz,hz'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := ({x}ᶜ))
      (show ∀ᶠ z in 𝓝 x, z ∈ ball x r from ball_mem_nhds x hr)).and self_mem_nhdsWithin).exists
    exact hz' (reading_inj d hu (interior_subset (hb hz).2) (interior_subset hx) (ht z hz))
  have ha : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (X i) (ball x r) :=
    he.mono (fun _ hi _ hz => (hi _ (hb hz).1).1)
  apply TauCeti.hurwitz_forall_ne isOpen_ball isPreconnected_ball
    (ha.mono fun _ h => h.differentiableOn) hl _ hc x (mem_ball_self hr) rfl
  apply Eventually.frequently
  filter_upwards [he] with i hi z hz e
  exact hn (e ▸ (hi z (hb hz).1).2)

theorem compose (d : Reading X U Z s A) (hu : InjOn U A) (hx : x ∈ interior A)
    (hf : ∀ z ∈ D₀, Moves F f z)
    (he : ∀ᶠ p in AnalyticMotion.along x,
      X p.1 p.2 ∈ D₀ ∧ Y₀ p.1 p.2 = F p.1 (X p.1 p.2)) :
    Z x ∈ D₀ ∧ Moves Y₀ (f ∘ Z) x := by
  have hh := retained d hu hx (he.mono fun _ hi => hi.1)
  exact ⟨hh,((hf _ hh).comp (d.moves _ hx)).replace (he.mono fun _ hi => hi.2)⟩

end LeanLibrary.PhysicalLimit
