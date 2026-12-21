module

public import LeanLibrary.ComplexDynamics.EndSlope.Limit

/-! The two limiting slopes of the initial chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndSlope

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.SecondMultiplier
variable {d : ℕ → ℂ}

/-- The selected fixed point and the limiting lift increment. -/
structure AtEnd (h : ℂ → ℂ) (a : ℂ) (d : ℕ → ℂ) (s b : ℂ) : Prop where
  vertical : ∀ n : ℕ, (d n).re = 0
  side : (Tendsto (fun n => a.re*(d n).im) atTop atTop ∧ s = 0) ∨
    (Tendsto (fun n => a.re*(d n).im) atTop atBot ∧ s = fixedPt h a)
  small : s ∈ localDisk
  step : increment h a s = b

theorem upper (p : Input h a) (hd : ∀ n : ℕ, (d n).re = 0)
    (ht : Tendsto (fun n => a.re*(d n).im) atTop atTop) : AtEnd h a d 0 1 :=
  ⟨hd,Or.inl ⟨ht,rfl⟩,by norm_num [localDisk,radius],(increment_ends p).1⟩

theorem lower (p : Input h a) (hd : ∀ n : ℕ, (d n).re = 0)
    (ht : Tendsto (fun n => a.re*(d n).im) atTop atBot) :
    AtEnd h a d (fixedPt h a) (-beta h a / a) :=
  ⟨hd,Or.inr ⟨ht,rfl⟩,(fixed_location p).2,(increment_ends p).2⟩

theorem AtEnd.subseq (e : AtEnd h a d s b) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    AtEnd h a (d ∘ σ) s b := by
  refine ⟨fun _ => e.vertical _,?_,e.small,e.step⟩
  rcases e.side with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨ht.comp hσ.tendsto_atTop,hs⟩
  exact Or.inr ⟨ht.comp hσ.tendsto_atTop,hs⟩

theorem AtEnd.project (e : AtEnd h a d s b) (p : Passage h a D R ρ W) {v : ℕ → ℂ}
    (hv : Tendsto v atTop (𝓝 z)) (hz : z ∈ strip) :
    Tendsto (fun n => tau a (fixedPt h a) (W (v n + d n))) atTop (𝓝 s) := by
  have hh : ∀ᶠ n in atTop, v n + d n ∈ strip :=
    (hv.eventually (strip_open.eventually_mem hz)).mono fun _ ht => shift_mem e.vertical ht _
  have ht := projected_ends p.range.sector p.control.start.chart p.control.start.slope (fixedPt h a) hh
  have hl : Tendsto (fun n => a.re*(v n).im) atTop (𝓝 (a.re*z.im)) :=
    (continuous_im.continuousAt.tendsto.comp hv).const_mul _
  rcases e.side with ⟨hp,rfl⟩|⟨hp,rfl⟩
  · exact ht.1 (by simpa only [add_im,mul_add] using hl.add_atTop hp)
  exact ht.2 (by simpa only [add_im,mul_add] using hl.add_atBot hp)

theorem AtEnd.jump (e : AtEnd h a d s b) (p : Passage h a D R ρ W) (hz : z ∈ seam) :
    Tendsto (fun n => W (z+d n+1) - W (z+d n)) atTop (𝓝 b) := by
  have hc := (increment_analytic p.control.input _ e.small).continuousAt.tendsto.comp
    (e.project p tendsto_const_nhds (seam_strip hz).1)
  rw [← e.step]
  apply hc.congr'
  filter_upwards with n
  have ht : z+d n ∈ seam := by simpa [seam,e.vertical] using hz
  rw [p.control.start.chart.conjugates _ ht,liftMap,add_sub_cancel_left]
  rfl

end LeanLibrary.EndSlope
