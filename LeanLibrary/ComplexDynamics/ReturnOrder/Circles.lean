module

public import LeanLibrary.ComplexDynamics.ReturnOrder.Power

/-! Small circles at the selected end in either orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnOrder

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open scoped Real

def level (s : ℂ) (h t : ℝ) : ℂ := t + s*h*I

def circlePoint (s : ℂ) (h t : ℝ) := panel s .a (level s h t)

variable {h t' : ℝ}

theorem parts (hs : Sign s) (h t : ℝ) :
    (level s h t).re = t ∧ s.re*(level s h t).im = h := by
  rcases hs with rfl|rfl <;> simp [level,mul_re,mul_im]

theorem closed (s : ℂ) (h : ℝ) : level s h 2 = level s h 1 + 1 := by
  norm_num [level];ring

theorem level_strip (hs : Sign s) (h : ℝ) (ht : t' ∈ Set.Icc (1:ℝ) 2) :
    level s h t' ∈ CubicLog.strip := by
  simpa only [CubicLog.strip,mem_ofPred_eq,mem_Icc,(parts hs h t').1] using ht

theorem level_cell (hs : Sign s) (hh : 0 ≤ h) (ht : t' ∈ Set.Icc (1:ℝ) 2) :
    level s h t' ∈ cell s .a :=
  ⟨level_strip hs h ht,by rw [(parts hs h t').2];linarith,Or.inr rfl⟩

theorem circle_cont (hs : Sign s) (h : ℝ) : ContinuousOn (circlePoint s h) (Set.Icc 1 2) :=
  (panel_continuous hs .a).comp
    (show Continuous (level s h) by unfold level;fun_prop).continuousOn
    (fun _ ht => level_strip hs h ht)

theorem circle_closed (hs : Sign s) (hh : 0 ≤ h) : circlePoint s h 2 = circlePoint s h 1 := by
  have hx : (level s h 1).re = 1 := (parts hs h 1).1
  have hr := (CubicLog.left hs hx).1
  have e := (left_threshold hs hx).1.mpr (by rw [(parts hs h 1).2];exact hh)
  rw [circlePoint,circlePoint,closed,panel,panel,change_side hs]
  exact (inner_gluing s hr e).1.symm

theorem principal_bound (hu : u ∈ half) :
    ‖value s .a u‖ ≤ 9/4 * ‖u^2‖ := by
  let v := principal u
  have hv : v ∈ closedRegion := (principal_spec hu).1
  have ht : 2/3 ≤ ‖1+v^2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re,one_re,pow_two,mul_re];nlinarith [hv.2]
  rw [← value_model (s := (1:ℂ)) (Or.inl rfl) .a hu,model,norm_mul,norm_pow]
  change ‖v^2‖ ≤ 9/4 * (‖v^2‖ * ‖1+v^2‖^2)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)

theorem circles_near (hs : Sign s) {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z) :
    ∀ᶠ h : ℝ in atTop, ∀ t ∈ Set.Icc (1:ℝ) 2, p (circlePoint s h t) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have ht : Tendsto (fun h : ℝ => 9/4 * (4/27 * Real.exp (-(2*π)*h))) atTop (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => -(2*π)*h) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    simpa using (((Real.tendsto_exp_atBot.comp hh).const_mul ((4:ℝ)/27)).const_mul ((9:ℝ)/4))
  filter_upwards [eventually_ge_atTop (0:ℝ),ht (gt_mem_nhds hε)] with h hh h'
  intro t ht
  have hm := level_strip hs h ht
  refine he ⟨mem_ball_zero_iff.mpr ?_,panel_ne hs (level_cell hs hh ht)⟩
  apply lt_of_le_of_lt (principal_bound (s := s) (mark_mem hs hm))
  rwa [scale hs,(parts hs h t).2]

end LeanLibrary.ReturnOrder
