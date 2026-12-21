module

public import LeanLibrary.ComplexDynamics.PullbackPair.Quadratic

/-! The globally chosen inverse branch is compatible with the local two-sheeted pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PullbackPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem branch_pulled (hg : Branch f S g) (hu : u ∈ X) (hh : safe (project u)) :
    Pulled f S (u^2) (g u ^ 2) := by
  refine ⟨hg.source u hu,hg.equation u hu,?_,(hg.maps hu).2.1,fun hz => outgoing hg hu hz⟩
  have hn := branch_off_axis hg hu hh
  have hp := (hg.maps hu).1
  rw [mem_slitPlane_iff,div_re,div_im]
  norm_num [mul_re,mul_im,sq]
  by_cases hr : (g u).re = 0
  · left
    rw [hr]
    have hs := normSq_pos.mpr hp
    have hc := sq_pos_of_ne_zero hn
    simp only [zero_mul,zero_sub,mul_neg,neg_neg]
    rw [← sq];positivity
  · right
    have hc := mul_ne_zero hr hn
    simp only [mul_comm (g u).im,← two_mul]
    exact ⟨mul_ne_zero (by norm_num) hc,hp⟩

end LeanLibrary.PullbackPair
