module

public import LeanLibrary.ComplexDynamics.MovingHornLog.Transfer

/-! MovingHornLog — Reading. -/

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

theorem link {K : Set ℂ} (ha : Convex ℝ A) (hx : x ∈ K) (hk : IsCompact K)
    (hi : K ⊆ A) (hc : IsPreconnected K) (hy : y ∈ interior A) :
    ∃ B, IsCompact B ∧ B ⊆ A ∧ IsPreconnected B ∧ K ⊆ B ∧ y ∈ interior B := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have he : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hp := IsPreconnected.union x hx (left_mem_segment ℝ x y) hc
    (convex_segment (𝕜 := ℝ) x y).isPreconnected
  exact ⟨(K ∪ segment ℝ x y) ∪ closedBall y r,
    (hk.union he).union (isCompact_closedBall _ _),
    union_subset (union_subset hi (ha.segment_subset (hi hx) (interior_subset hy))) hb,
    IsPreconnected.union y (Or.inr (right_mem_segment ℝ x y))
      (mem_closedBall_self hr.le) hp (convex_closedBall _ _).isPreconnected,
    fun _ hz => Or.inl (Or.inl hz),interior_mono subset_union_right
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds y hr))⟩

structure Reading (X : ℕ → ℂ → ℂ) (U Z : ℂ → ℂ) (s : ℂ) (A : Set ℂ) : Prop where
  moves : ∀ z ∈ interior A, Moves X Z z
  continuous : ContinuousOn Z A
  projects : ∀ z ∈ A, Complex.exp (ChildLift.factor s * Z z) = U z / criticalValue

theorem Data.reading (d : Data F X U s A) (b : Anchor X A p x c)
    {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ A) (hc : IsPreconnected K)
    (hx : x ∈ K) (hp : ∀ᶠ n in atTop, p n ∈ K) :
    ∃ Z, Reading X U Z s A ∧ Z x = c := by
  obtain ⟨W,hW,he⟩ := ChildLift.log_convex d.convex b.inside d.regular.continuousOn d.nonzero
  have ha : Complex.exp (ChildLift.factor s*c) = U x / criticalValue := by
    have hh := ((d.motion _ b.inside).limit.eval (u := id) tendsto_id b.points).div_const criticalValue
    apply tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp
      (b.reading.const_mul (ChildLift.factor s)))
    apply hh.congr'
    filter_upwards [hp,d.compact K hk hi] with n hn hm
    exact (hm.2.2 _ hn).symm
  refine ⟨branch s W x c,⟨?_,?_,?_⟩,by simp [branch]⟩
  · intro y hy
    obtain ⟨B,hB,hA,hp',hK,hy'⟩ := link d.convex hx hk hi hc hy
    exact d.local_limit b hB hA hp' (hp.mono fun _ hz => hK hz) hW he hy'
  · exact ((hW.sub continuousOn_const).div_const _).add continuousOn_const
  intro z hz
  rw [branch,mul_add,mul_div_cancel₀ _ (ChildLift.nonzero d.sign),Complex.exp_add,
    Complex.exp_sub,he _ hz,he _ b.inside,ha]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (d.nonzero _ b.inside)]

theorem Data.moving (d : Data F X U s A) (b : Anchor X A p x c) (hx : x ∈ interior A) :
    ∃ Z, Reading X U Z s A ∧ Z x = c := by
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact d.reading b (isCompact_closedBall x r) hi (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self hr.le) (b.points.eventually (closedBall_mem_nhds x hr))

end LeanLibrary.MovingHornLog
