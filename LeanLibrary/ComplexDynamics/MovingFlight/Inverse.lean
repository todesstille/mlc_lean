module

public import LeanLibrary.ComplexDynamics.MovingFlight.Sheet

/-! Joint continuity, analytic evaluation, and inversion on moving open domains. -/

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

variable {Δ : ℂ → Set ℂ}

theorem Sheet.joint (d : Sheet F Δ) (hx : x ∈ Δ p) :
    ContinuousAt (uncurry F) (p,x) := by
  obtain ⟨U,V,M,hp,hx',_,b⟩ := d.local_bound hx
  have hh : TendstoLocallyUniformlyOn (fun q : ℂ × ℂ => F q.1) (F p) (𝓝 (p,x)) V := by
    intro W hw z hz
    obtain ⟨T,ht,he⟩ := b.uniform hp W hw z hz
    exact ⟨T,ht,(show Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) from continuousAt_fst).eventually he⟩
  have hv : Tendsto Prod.snd (𝓝 (p,x)) (𝓝[V] x) := by
    rw [nhdsWithin_eq_nhds.mpr (b.domain.mem_nhds hx')]
    exact continuousAt_snd
  exact hh.tendsto_comp (b.horizontal _ hp _ hx').continuousAt.continuousWithinAt hx' hv

theorem Sheet.along (d : Sheet F Δ) (hy : AnalyticAt ℂ y₀ p) (hx : y₀ p ∈ Δ p) :
    AnalyticAt ℂ (fun q => F q (y₀ q)) p := by
  obtain ⟨U,V,M,hp,hx',_,b⟩ := d.local_bound hx
  obtain ⟨T,ht,ho,hp'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (b.parameters.mem_nhds hp)
      (inter_mem (hy.continuousAt (b.domain.mem_nhds hx')) hy.eventually_analyticAt))
  have b' : MovingMark.Bounded F T V M := ⟨ho,b.domain,
    fun q hq => b.horizontal _ (ht hq).1,fun z hz q hq => b.vertical z hz q (ht hq).1,
    fun _ hq => b.bound _ (ht hq).1⟩
  exact b'.along (y := y₀) (fun _ hq => (ht hq).2.1) (fun _ hq => (ht hq).2.2) p hp'

theorem Sheet.inverse (d : Sheet F Δ) {b : ℂ → ℂ}
    (hb : AnalyticAt ℂ b p) (hy : ∀ᶠ q in 𝓝 p, y₀ q ∈ Δ q ∧ F q (y₀ q) = b q) :
    AnalyticAt ℂ y₀ p := by
  obtain ⟨hx,he⟩ := hy.self_of_nhds
  obtain ⟨U,V,M,hp,hx',hd,e⟩ := d.local_bound hx
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (e.domain.mem_nhds hx')
  have disk (q) (hq : q ∈ U) : Disk (F q) (y₀ p) r :=
    ⟨hr,(e.horizontal _ hq).mono hr',(d.injective q).mono (hr'.trans (hd q hq))⟩
  have hl := (hb.continuousAt.tendsto.sub (e.vertical _ hx' _ hp).continuousAt.tendsto).norm
  have ht := (((e.uniform_deriv hp).tendsto_at hx').norm.const_mul r).div_const 4
  have hs : ‖b p-F p (y₀ p)‖ < r * ‖deriv (F p) (y₀ p)‖ / 4 := by
    rw [he,sub_self,norm_zero]
    exact div_pos (mul_pos hr (norm_pos_iff.mpr (disk p hp).regular)) (by norm_num)
  have hc : ∀ᶠ q in 𝓝 p, q ∈ U ∧ y₀ q ∈ V ∧ F q (y₀ q) = b q ∧ AnalyticAt ℂ b q := by
    filter_upwards [e.parameters.mem_nhds hp,hy,hl.eventually_lt ht hs,hb.eventually_analyticAt]
      with q hq hy' hh hq'
    obtain ⟨v,hv,hv'⟩ := disk_cover (disk q hq) hh
    have hv'' := d.injective q (hd q hq (hr' hv)) hy'.1 (hv'.trans hy'.2.symm)
    exact ⟨hq,hv'' ▸ hr' hv,hy'.2,hq'⟩
  obtain ⟨T,hs',ho,hp'⟩ := _root_.mem_nhds_iff.mp hc
  have e' : MovingMark.Bounded F T V M := ⟨ho,e.domain,
    fun _ hq => e.horizontal _ (hs' hq).1,fun _ hz _ hq => e.vertical _ hz _ (hs' hq).1,
    fun _ hq => e.bound _ (hs' hq).1⟩
  exact e'.analytic_mark (fun q hq => (d.injective q).mono (hd _ (hs' hq).1))
    (fun _ hq => (hs' hq).2.1) (fun _ hq => (hs' hq).2.2.1)
    (fun _ hq => (hs' hq).2.2.2) p hp'

end LeanLibrary.MovingFlight
