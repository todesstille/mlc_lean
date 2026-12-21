module

public import LeanLibrary.ComplexDynamics.MovingFlight.Poles

/-! Local uniform bounds for open families of injective slices. -/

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

/-- Only slice analyticity and injectivity are required. The source of a
slice is allowed to move, without a prescribed boundary parametrization. -/
structure Sheet (F : ℂ → ℂ → ℂ) (V : ℂ → Set ℂ) : Prop where
  domain : ∀ p z, z ∈ V p → ∀ᶠ q : ℂ × ℂ in 𝓝 (p,z), q.2 ∈ V q.1
  horizontal : ∀ p, AnalyticOnNhd ℂ (F p) (V p)
  vertical : ∀ p z, z ∈ V p → AnalyticAt ℂ (fun q => F q z) p
  injective : ∀ p, InjOn (F p) (V p)

variable {Δ : ℂ → Set ℂ}

theorem disk_bound (d : Disk f w R) (hz : z ∈ ball w (R/2)) :
    ‖f z‖ ≤ 17 * ‖f w‖ + 16 * ‖f (w+(R/2:ℝ))‖ := by
  let v : ℂ := w + (R/2:ℝ)
  have hr := d.positive
  have he : ‖v-w‖ = R/2 := by simp [v,hr.le]
  have hv : v ∈ ball w R := by rw [mem_ball,dist_eq_norm,he];linarith
  have hh := (d.bounds hv).1
  rw [he] at hh
  have hx : ‖z-w‖ < R/2 := by rwa [← dist_eq_norm]
  have hc := (d.bounds (ball_subset_ball (half_le_self hr.le) hz)).2
  have hw : ‖z-w‖/R < 1/2 := (div_lt_iff₀ hr).mpr (by linarith)
  have h₁ : (1/2:ℝ)^2 ≤ (1-‖z-w‖/R)^2 := by gcongr;linarith
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (norm_nonneg (f z-f w))).trans hc
  change _ ≤ 17 * ‖f w‖ + 16 * ‖f v‖
  linarith [mul_le_mul_of_nonneg_right hx.le (norm_nonneg (deriv f w)),
    norm_sub_le (f v) (f w),norm_sub_norm_le (f z) (f w)]

theorem Sheet.local_bound (d : Sheet F Δ) (hx : x ∈ Δ p) :
    ∃ U V M, p ∈ U ∧ x ∈ V ∧ (∀ q ∈ U, V ⊆ Δ q) ∧ MovingMark.Bounded F U V M := by
  obtain ⟨O,ho,T,ht,h₀⟩ := mem_nhds_prod_iff.mp (d.domain p x hx)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ht
  have h (q) (hq : q ∈ O) : ball x r ⊆ Δ q :=
    fun z hz => h₀ (show (q,z) ∈ O ×ˢ T from ⟨hq,hb hz⟩)
  let v := x+(r/2:ℝ)
  have hv : v ∈ ball x r := by
    rw [mem_ball,dist_eq_norm]
    simp [v,abs_of_pos hr];linarith
  let m := fun q => 17 * ‖F q x‖ + 16 * ‖F q v‖
  have hc : ContinuousAt m p := (continuousAt_const.mul (d.vertical _ _ hx).continuousAt.norm).add
    (continuousAt_const.mul (d.vertical _ _ (h p (mem_of_mem_nhds ho) hv)).continuousAt.norm)
  obtain ⟨U,hu,hU,hp⟩ := _root_.mem_nhds_iff.mp (inter_mem ho
    (hc (gt_mem_nhds (lt_add_one (m p)))))
  have hk (q) (hq : q ∈ U) : ball x (r/2) ⊆ Δ q :=
    (ball_subset_ball (half_le_self hr.le)).trans (h q (hu hq).1)
  refine ⟨U,ball x (r/2),m p+1,hp,mem_ball_self (half_pos hr),hk,
    hU,isOpen_ball,fun q hq => (d.horizontal q).mono (hk _ hq),
    fun _ hz q hq => d.vertical _ _ (hk q hq hz),?_⟩
  intro q hq z hz
  have hr' := h q (hu hq).1
  exact (disk_bound (f := F q) ⟨hr,(d.horizontal q).mono hr',(d.injective q).mono hr'⟩ hz).trans
    (le_of_lt (hu hq).2)

end LeanLibrary.MovingFlight
