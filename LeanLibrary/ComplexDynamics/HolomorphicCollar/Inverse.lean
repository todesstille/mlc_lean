module

public import LeanLibrary.ComplexDynamics.HolomorphicCollar.Joint

/-! Open images and holomorphic inverses of univalent families on moving domains. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HolomorphicCollar

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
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

variable {Δ : ℂ → Set ℂ}

theorem sheet_analytic (d : Sheet F Δ) (hx : x ∈ Δ p) :
    AnalyticAt ℂ (uncurry F) (p,x) := by
  obtain ⟨U,V,M,hp,hx',_,b⟩ := d.local_bound hx
  have ha : DifferentiableOn ℂ (uncurry F) (U ×ˢ V) :=
    fun _ hz => (joint_differentiable b hz.1 hz.2).differentiableWithinAt
  exact ha.analyticAt_of_finiteDimensional
    ((b.parameters.prod b.domain).mem_nhds ⟨hp,hx'⟩)

theorem slice_sheet (ho : IsOpen S) (hv : IsOpen V)
    (ha : ∀ p ∈ S, AnalyticOnNhd ℂ (F p) V)
    (hb : ∀ z ∈ V, AnalyticOnNhd ℂ (fun p => F p z) S)
    (hi : ∀ p ∈ S, InjOn (F p) V) :
    Sheet F (fun p => {z | p ∈ S ∧ z ∈ V}) where
  domain _ _ hz := (ho.prod hv).eventually_mem hz
  horizontal _ _ hz := ha _ hz.1 _ hz.2
  vertical _ _ hz := hb _ hz.2 _ hz.1
  injective _ _ hx _ hy he := hi _ hx.1 hx.2 hy.2 he

theorem joint_of_slices (ho : IsOpen S) (hv : IsOpen V)
    (ha : ∀ p ∈ S, AnalyticOnNhd ℂ (F p) V)
    (hb : ∀ z ∈ V, AnalyticOnNhd ℂ (fun p => F p z) S)
    (hi : ∀ p ∈ S, InjOn (F p) V) :
    AnalyticOnNhd ℂ (uncurry F) (S ×ˢ V) :=
  fun _ hz => sheet_analytic (slice_sheet ho hv ha hb hi) hz

theorem open_range (d : Sheet F Δ) (hy : y ∈ F p '' Δ p) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (p,y), q.2 ∈ F q.1 '' Δ q.1 := by
  obtain ⟨w,hw,rfl⟩ := hy
  obtain ⟨U,V,M,hp,hw',hd,e⟩ := d.local_bound hw
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.domain.mem_nhds hw')
  have disk (q) (hq : q ∈ U) : Disk (F q) w r :=
    ⟨hr,(e.horizontal _ hq).mono hr',(d.injective q).mono (hr'.trans (hd q hq))⟩
  have tf : Tendsto Prod.fst (𝓝 (p,F p w)) (𝓝 p) := continuousAt_fst
  have tg : Tendsto Prod.snd (𝓝 (p,F p w)) (𝓝 (F p w)) := continuousAt_snd
  have hl := tg.sub
    ((e.vertical _ hw' _ hp).continuousAt.tendsto.comp tf)
  have ht := (((e.uniform_deriv hp).tendsto_at hw').norm.const_mul r).div_const 4
  have hs : ‖F p w-F p w‖ < r * ‖deriv (F p) w‖ / 4 := by
    rw [sub_self,norm_zero]
    exact div_pos (mul_pos hr (norm_pos_iff.mpr (disk p hp).regular)) (by norm_num)
  filter_upwards [tf.eventually (e.parameters.eventually_mem hp),
    hl.norm.eventually_lt (ht.comp tf) hs] with q hq hh
  exact image_mono (hr'.trans (hd q.1 hq)) (disk_cover (disk _ hq) hh)

theorem inverse_sheet (d : Sheet F Δ) :
    Sheet (fun p => invFunOn (F p) (Δ p)) (fun p => F p '' Δ p) where
  domain _ _ hy := open_range d hy
  horizontal p y hy := by
    have d' : Sheet (fun _ => F p) (fun _ => Δ p) := by
      refine ⟨fun u z hz => ?_,fun _ => d.horizontal p,fun _ _ _ => analyticAt_const,
        fun _ => d.injective p⟩
      have ht : Tendsto (fun q : ℂ × ℂ => (p,q.2)) (𝓝 (u,z)) (𝓝 (p,z)) :=
        continuousAt_const.prodMk_nhds continuousAt_snd
      exact ht.eventually (d.domain p z hz)
    apply d'.inverse (b := id) analyticAt_id
    have ht : Tendsto (fun z => (p,z)) (𝓝 y) (𝓝 (p,y)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [ht.eventually (open_range d hy)] with z hz using invFunOn_pos hz
  vertical p y hy := by
    apply d.inverse (b := fun _ => y) analyticAt_const
    have ht : Tendsto (fun q => (q,y)) (𝓝 p) (𝓝 (p,y)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht.eventually (open_range d hy)] with q hq using invFunOn_pos hq
  injective p x hx y hy he :=
    (invFunOn_pos hx).2.symm.trans ((congrArg (F p) he).trans (invFunOn_pos hy).2)

theorem inverse_analytic (d : Sheet F Δ) (hy : y ∈ F p '' Δ p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => invFunOn (F q.1) (Δ q.1) q.2) (p,y) :=
  sheet_analytic (inverse_sheet d) hy

end LeanLibrary.HolomorphicCollar
