module

public import LeanLibrary.ComplexDynamics.HolomorphicCollar.Central

/-! Joint complex differentiability from locally bounded analytic slices. -/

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

theorem joint_slopes (b : MovingMark.Bounded F S V K) (hp : p ∈ S) (hx : x ∈ V) :
    Tendsto (fun q : ℂ × ℂ => dslope (F q.1) x q.2) (𝓝 (p,x)) (𝓝 (deriv (F p) x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd := (b.horizontal _ hp).deriv _ hx
  obtain ⟨O,ho,hh⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
    (b.uniform_deriv hp) (ε/4) (by positivity) x hx
  rw [b.domain.nhdsWithin_eq hx] at ho
  have he := hd.continuousAt.preimage_mem_nhds (ball_mem_nhds (deriv (F p) x)
    (by positivity : 0 < ε/4))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem ho he) (b.domain.mem_nhds hx))
  have hf : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have hg : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hf.eventually hh,hf.eventually_mem (b.parameters.mem_nhds hp),
    hg.eventually_mem (ball_mem_nhds x hr)] with q hq hq' hy'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (slope_bound hr ((b.horizontal _ hq').mono (hu.trans inter_subset_right))
    (ε := ε/2) ?_ hy') (by linarith)
  intro w hw
  obtain ⟨⟨hs',ht⟩,_⟩ := hu hw
  have hl := hq w hs'
  rw [comp_apply,dist_comm] at hl
  rw [← dist_eq_norm]
  exact (dist_triangle _ (deriv (F p) w) _).trans (by linarith [mem_ball.mp ht])

theorem joint_differentiable (b : MovingMark.Bounded F S V K) (hp : p ∈ S) (hx : x ∈ V) :
    DifferentiableAt ℂ (uncurry F) (p,x) := by
  let G (q : ℂ × ℂ) := F q.1 q.2 - F q.1 x
  have hd : HasFDerivAt G (deriv (F p) x • ContinuousLinearMap.snd ℂ ℂ ℂ) (p,x) := by
    refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
    intro c hc
    filter_upwards [Metric.tendsto_nhds.mp (joint_slopes b hp hx) c hc] with q hq
    rw [dist_eq_norm] at hq
    have hu : ‖q.2-x‖ ≤ ‖q-(p,x)‖ := norm_snd_le (q-(p,x))
    change ‖F q.1 q.2-F q.1 x-(F p x-F p x)-deriv (F p) x * (q.2-x)‖ ≤ _
    rw [sub_self,sub_zero,← sub_smul_dslope,smul_eq_mul,mul_comm (q.2-x),← sub_mul,norm_mul]
    exact mul_le_mul hq.le hu (norm_nonneg _) hc.le
  have he := (b.vertical _ hx _ hp).differentiableAt.comp (p,x) (differentiableAt_fst (𝕜 := ℂ))
  convert hd.differentiableAt.add he using 1
  funext q
  exact (sub_add_cancel _ _).symm

end LeanLibrary.HolomorphicCollar
