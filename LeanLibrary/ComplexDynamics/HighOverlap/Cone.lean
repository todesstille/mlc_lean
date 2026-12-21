module

public import LeanLibrary.ComplexDynamics.CompactDiagram.Result

/-! A forward invariant cone for the inverse path on the parabolic end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighOverlap

open LeanLibrary.ParabolicReturn LeanLibrary.PerturbedAtlas

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.CompactDiagram LeanLibrary.RepellingFatou
open LeanLibrary.FixedPointSplitting LeanLibrary.QuantitativeInverse
open LeanLibrary.SourceMotion LeanLibrary.AnalyticMotion
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

/-- Linear functional on each half-plane. Its slope lies strictly between
the maximal drift slope and the lower bound furnished by the strip. -/
def margin (z : ℂ) := |z.im| - 0.579*z.re

theorem drift_slope (hz : ‖z‖ ≤ 5) : |z.im| ≤ 0.579*(10+z.re) := by
  have hh : (0.579*z.re-|z.im|)^2 ≤ (1+0.579^2)*5^2 := by
    have hl := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [norm2] at hl
    have ht := sq_nonneg (z.re+0.579*|z.im|)
    nlinarith [sq_abs z.im]
  nlinarith

theorem gain (hz : ‖z-w-10‖ ≤ 5) : margin z ≤ margin w := by
  have ht := drift_slope hz
  simp only [sub_re,sub_im] at ht
  norm_num at ht
  unfold margin
  linarith [abs_add_le (z.im-w.im) w.im,show |z.im-w.im+w.im| = |z.im| by simp]

theorem dominates (z : ℂ) : margin z ≤ 2*‖z‖ := by
  unfold margin
  linarith [abs_im_le_norm z,(abs_le.mp (abs_re_le_norm z)).1,norm_nonneg z]

theorem cone (hz : 0.58*(z-27).re < |(z-27).im|) :
    ‖z‖/2000 - 20 ≤ margin z := by
  norm_num at hz
  have hh := Complex.norm_le_abs_re_add_abs_im z
  unfold margin
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h] at hh
    linarith
  rw [abs_of_nonpos h] at hh
  linarith [abs_nonneg z.im]

theorem invariant (hg : Branch f S g) (hu : u ∈ X) (hm : 10^9 ≤ margin (project u)) (n : ℕ) :
    10^9 ≤ margin (project (g^[n] u)) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.trans (gain (drift hg (hg.maps.iterate n hu)
      (by linarith [dominates (project (g^[n] u))])))

theorem stays (hg : Branch f S g) (hu : u ∈ X) (hm : 10^9 ≤ margin (project u)) (n : ℕ) :
    (g^[n] u)^2 ∈ localDisk := by
  have hh := invariant hg hu hm n
  have hl := dominates (project (g^[n] u))
  rw [project_norm] at hl
  have he : 0 < ‖g^[n] u‖^2 := pow_pos (norm_pos_iff.mpr (hg.maps.iterate n hu).1) _
  have ht := (le_div_iff₀ he).mp (show (10:ℝ)^9/2 ≤ 4/‖g^[n] u‖^2 by linarith)
  rw [localDisk,mem_ball_zero_iff,norm_pow,QuantitativeInverse.radius]
  linarith

end LeanLibrary.HighOverlap
