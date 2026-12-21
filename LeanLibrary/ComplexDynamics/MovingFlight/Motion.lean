module

public import LeanLibrary.ComplexDynamics.MovingFlight.Inverse

/-! The domain of a finite flight is open in the product of parameter and source. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlight

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable (m₀ : Moving F A S D₀ r₀ R₀ η ρ D R N)

def seed (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (R : ℝ) (p : ℂ) := initial (F p) (A p) R

include m₀

theorem passage (hp : p ∈ S) : Passage (F p) (A p) D R ρ (seed F A R p) :=
  m₀.setup.start (m₀.base p hp) (m₀.range hp) (m₀.sectorial p hp) (m₀.room p hp)

theorem motion : LiftSeam.Motion F A S D₀ η :=
  ⟨m₀.domain,m₀.angle,m₀.joint,fun p hp => m₀.setup.setup.provides _ (m₀.base p hp)
    _ (m₀.range hp) (m₀.sectorial p hp).1⟩

theorem theta_sheet : Sheet (fun p => liftMap (F p) (A p))
    (fun p => {z | p ∈ S ∧ z ∈ theta (A p) D}) := by
  constructor
  · intro p z hz
    have hc : Tendsto (fun q : ℂ × ℂ => A q.1) (𝓝 (p,z)) (𝓝 (A p)) :=
      (m₀.angle _ hz.1).continuousAt.tendsto.comp continuousAt_fst
    have hh := moving_theta hc (show Tendsto Prod.snd (𝓝 (p,z)) (𝓝 z) from continuousAt_snd)
      (m₀.sectorial p hz.1).1 (m₀.setup.setup.size.trans_le m₀.setup.exclusion) hz.2
    have hp : ∀ᶠ q : ℂ × ℂ in 𝓝 (p,z), q.1 ∈ S :=
      continuousAt_fst.preimage_mem_nhds (m₀.domain.mem_nhds hz.1)
    exact hp.and hh
  · exact fun p z hz => (passage m₀ hz.1).lift.analytic z hz.2
  · exact fun p z hz => (motion m₀).lift_along hz.1 (analyticAt_const (v := z))
      (theta_mono m₀.setup.exclusion hz.2)
  · exact fun p _ hx _ hy he => (passage m₀ hx.1).lift.injective hx.2 hy.2 he

theorem origin_sheet : Sheet (fun p => extended (F p) (A p) (seed F A R p) N)
    (fun p => {z | p ∈ S ∧ z ∈ wide N}) := by
  constructor
  · intro p z hz
    exact (m₀.domain.prod (wide_open N)).eventually_mem (show (p,z) ∈ S ×ˢ wide N from hz)
  · exact fun p z hz => (passage m₀ hz.1).wide_analytic (m₀.length p hz.1) z hz.2
  · exact fun p z hz => (m₀.setup.variation m₀.domain m₀.angle m₀.joint m₀.base
      m₀.range m₀.sectorial m₀.room m₀.length hz.2).1 p hz.1
  · intro p x hx y hy he
    apply (passage m₀ hx.1).wide_unique (m₀.length p hx.1) hx.2 hy.2
    exact congrArg (tau (A p) (fixedPt (F p) (A p))) he

theorem reaches (hp : p ∈ S) (hx : x ∈ allowed (F p) (A p) D (seed F A R p) N n) :
    ∀ j ≤ n, ∀ᶠ q : ℂ × ℂ in 𝓝 (p,x),
      endpoint (F q.1) (A q.1) (seed F A R q.1) N j q.2 ∈ theta (A q.1) D := by
  let Y (j : ℕ) (q : ℂ × ℂ) := endpoint (F q.1) (A q.1) (seed F A R q.1) N j q.2
  have hc (j) (hj : j ≤ n) : ContinuousAt (Y j) (p,x) := by
    induction j with
    | zero => exact (origin_sheet m₀).joint (p := p) (x := x) ⟨hp,hx.1⟩
    | succ i ih =>
      have hv := (theta_sheet m₀).joint (p := p) (x := Y i (p,x)) ⟨hp,hx.2 i (by omega)⟩
      have hh := hv.comp (f := fun q : ℂ × ℂ => (q.1,Y i q))
        (continuousAt_fst.prodMk_nhds (ih (by omega)))
      simpa only [Y,endpoint,iterate_succ_apply',comp_def,uncurry] using hh
  intro j hj
  have ha : Tendsto (fun q : ℂ × ℂ => A q.1) (𝓝 (p,x)) (𝓝 (A p)) :=
    (m₀.angle _ hp).continuousAt.tendsto.comp continuousAt_fst
  exact moving_theta ha (hc j hj) (m₀.sectorial p hp).1
    (m₀.setup.setup.size.trans_le m₀.setup.exclusion) (hx.2 j hj)

theorem final_sheet (n : ℕ) : Sheet (fun p => endpoint (F p) (A p) (seed F A R p) N n)
    (fun p => {z | p ∈ S ∧ z ∈ allowed (F p) (A p) D (seed F A R p) N n}) := by
  constructor
  · intro p z hz
    have hc := reaches m₀ hz.1 hz.2
    have ht := (eventually_all_finite (finite_Iic n)).mpr hc
    filter_upwards [(origin_sheet m₀).domain p z ⟨hz.1,hz.2.1⟩,ht] with q hq hq'
    exact ⟨hq.1,hq.2,hq'⟩
  · exact fun p z hz => BridgeMotion.analytic (passage m₀ hz.1) (m₀.length p hz.1) n _ hz.2
  · intro p z hz
    induction n with
    | zero => exact (origin_sheet m₀).vertical p z ⟨hz.1,hz.2.1⟩
    | succ i ih =>
      have h := ih ⟨hz.1,hz.2.1,fun j hj => hz.2.2 _ (by omega)⟩
      have he := (motion m₀).lift_along hz.1 h
        (theta_mono m₀.setup.exclusion (hz.2.2 i (by omega)))
      simpa only [endpoint,iterate_succ_apply'] using he
  · exact fun p _ hx _ hy he => BridgeMotion.unique (passage m₀ hx.1) (m₀.length p hx.1)
      n hx.2 hy.2 he

end LeanLibrary.MovingFlight
