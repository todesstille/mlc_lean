module

public import LeanLibrary.ComplexDynamics.SlowExternalDisk.Result

/-! Part I §4. Oscillation of a lifted periodic ray on an entire strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlowExternalArc

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

theorem differentiate (hc : Continuous B) (he : ∀ s ∈ S, exp (B s)= A s)
    (hx : x ∈ S) (hd : HasDerivAt A z x) :
    HasDerivWithinAt B (z/A x) S x := by
  have hn : A x ≠ 0 := by rw [← he x hx];exact exp_ne_zero _
  have hp : A x / A x ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hv := ((hasDerivAt_log hp).scomp x (hd.div_const (A x))).add_const (B x)
  simp only [div_self hn,inv_one,smul_eq_mul,mul_one] at hv
  have hh (s) (hs : s ∈ S) (h : |(B s-B x).im| < Real.pi) :
      B s = log (A s/A x)+B x := by
    rw [← he _ hs,← he _ hx,← exp_sub,log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le,sub_add_cancel]
  have hu : ∀ᶠ s in 𝓝 x, |(B s-B x).im| < Real.pi :=
    (show Continuous (fun s => |(B s-B x).im|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  apply hv.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hu,self_mem_nhdsWithin] with s hs hi
    exact hh s hi hs
  exact hh x hx (by simpa using Real.pi_pos)

theorem lift_interval (hh : x ≤ y) (ha : ContinuousOn A (Icc x y))
    (hne : ∀ s ∈ Icc x y, A s ≠ 0) : ∃ B, Continuous B ∧ ∀ s ∈ Icc x y, exp (B s)=A s := by
  obtain ⟨B,hB,he,_⟩ := logarithm (CrossingIntervals.extends_continuously hh ha)
    (fun s => hne _ (projIcc x y hh s).2)
  exact ⟨B,hB,fun s hs => (he s).trans (CrossingIntervals.agrees hh A hs)⟩

def input (u : ℂ) (x : ℝ) := radiusPoint u (Real.exp x)

theorem rate (u : ℂ) (x : ℝ) : HasDerivAt (input u) (-(Real.exp x:ℂ)*input u x) x := by
  have hh := ((Real.hasDerivAt_exp x).neg.exp.ofReal_comp).const_mul u
  unfold input radiusPoint
  simp only [Pi.neg_apply,ofReal_mul,ofReal_neg] at hh
  convert hh using 1
  ring

end LeanLibrary.SlowExternalArc
