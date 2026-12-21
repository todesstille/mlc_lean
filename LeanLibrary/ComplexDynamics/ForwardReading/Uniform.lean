module

public import LeanLibrary.ComplexDynamics.ForwardReading.Projection

/-! ForwardReading — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardReading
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

variable {D₀ D₁ : Set ℂ} {τ : ℕ → ℂ → ℂ}

def Across (F₀ : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a₀ : ℕ → ℂ) (s : ℂ)
    (U₀ : ℕ → ℂ → ℂ) (M : ℕ → ℝ) (Y₀ U₁ Z₁ : ℕ → ℂ → ℂ)
    (τ : ℕ → ℂ → ℂ) (D₀ : Set ℂ) (m i : ℕ) :=
  ∀ z ∈ D₀, Access (F₀ i) (Ω i) (a₀ i) s (U₀ i) (M i) m
    (Y₀ i (τ i z)) (U₁ i (τ i z)) (Z₁ i (τ i z))

theorem on_compact (q : Series F₀ Ω a₀ s k₀ M M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (hM : Tendsto M atTop atTop) (hc : IsCompact D₀)
    (hm : ∀ z ∈ D₀, Moves (fun i => Z₁ i ∘ τ i) Z z)
    (hb : ∀ᶠ i in atTop, MapsTo (τ i) D₀ (band (M₁ i))) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop, Across F₀ Ω a₀ s U₀ M Y₀ U₁ Z₁ τ D₀ m i := by
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn Z D₀ from fun z hz => (hm z hz).analytic.continuousAt.continuousWithinAt)
  obtain ⟨j,hj⟩ := exists_nat_gt (L+3)
  filter_upwards [eventually_ge_atTop j] with m hm'
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hm'
  filter_upwards [q,hb,hM.eventually (eventually_ge_atTop (L+3+m)),
    AnalyticMotion.uniform hc hm (by norm_num : (0:ℝ)<1)] with i hi ha hw ht
  intro z hz
  have hh : |(Z₁ i (τ i z)).re| < L+1 := by
    refine lt_of_le_of_lt (abs_re_le_norm _) ?_
    have he := norm_sub_le (Z₁ i (τ i z) - Z z) (- Z z)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
    exact he.trans_lt (by simpa only [add_comm,comp_apply] using
      add_lt_add_of_lt_of_le (ht z hz) (hL z hz))
  rw [abs_lt] at hh
  apply access hi (ha hz) <;> simp only [add_re,one_re,natCast_re] <;> linarith

def far (a : ℕ → ℂ) := fun i z => z+(a i)⁻¹

def Both (F₀ : ℕ → ℂ → ℂ) (Ω : ℕ → Set ℂ) (a₀ : ℕ → ℂ) (s : ℂ)
    (U₀ : ℕ → ℂ → ℂ) (M : ℕ → ℝ) (Y₀ U₁ Z₁ : ℕ → ℂ → ℂ)
    (v : ℕ → ℂ) (C : ℝ) :=
  ∀ D₀ D₁ : Set ℂ, IsCompact D₀ → D₀ ⊆ interior target → IsCompact D₁ → D₁ ⊆ outlet C →
    ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      Across F₀ Ω a₀ s U₀ M Y₀ U₁ Z₁ (fun _ => id) D₀ m i ∧
      Across F₀ Ω a₀ s U₀ M Y₀ U₁ Z₁ (far v) D₁ m i

theorem two (q : Series F₀ Ω a₀ s k₀ M M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (hM : Tendsto M atTop atTop) (hN : Tendsto M₁ atTop atTop)
    (hr : OutletSelectionLimit.Range a₁ M₁ C)
    (hi : ∀ z ∈ interior target, Moves Z₁ Z z)
    (ho : ∀ z ∈ outlet C, Moves (OutletSelectionLimit.shifted a₁ Z₁) W z) :
    Both F₀ Ω a₀ s U₀ M Y₀ U₁ Z₁ a₁ C := by
  intro D₀ D₁ h₀ b₀ h₁ b₁
  have he : ∀ᶠ i in atTop, MapsTo id D₀ (band (M₁ i)) := by
    apply AnalyticMotion.compact (P := fun i z => z ∈ band (M₁ i)) h₀
    intro x hx
    have hu : ∀ᶠ z in 𝓝 x, z.re < x.re+1 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [point_limit.eventually (mem_interior_iff_mem_nhds.mp (b₀ hx)),
      point_limit.eventually hu,index_limit.eventually
      (hN.eventually (eventually_ge_atTop (x.re+1)))] with p hv hh hb
    exact ⟨hv,hh.le.trans hb⟩
  have hf : ∀ᶠ i in atTop, MapsTo (far a₁ i) D₁ (band (M₁ i)) := by
    apply AnalyticMotion.compact (P := fun i z => far a₁ i z ∈ band (M₁ i)) h₁
    intro x hx
    obtain ⟨j,hj,_⟩ := slice_room (b₁ hx)
    filter_upwards [point_limit.eventually ((slice_open C j).eventually_mem hj),
      index_limit.eventually (hr.slices j)] with p hv hb
    exact hb hv
  filter_upwards [on_compact (τ := fun _ => id) (Z := Z) q hM h₀ (fun _ hz => hi _ (b₀ hz)) he,
    on_compact (τ := far a₁) (Z := W) q hM h₁ (fun _ hz => ho _ (b₁ hz)) hf] with m hm hn
  exact hm.and hn

end LeanLibrary.ForwardReading
