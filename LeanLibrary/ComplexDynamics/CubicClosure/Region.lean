module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Result

/-! The principal cubic inverse up to the imaginary boundary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicClosure

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

/-- Component on the right, with its two boundary arcs and the critical segment. -/
def closedRegion := {v : ℂ | 0 ≤ v.re ∧ 3*v.im^2 ≤ 1+v.re^2}
def half := {u : ℂ | 0 ≤ u.re}

theorem closed_region : IsClosed closedRegion :=
  (isClosed_le (continuous_const (y := (0:ℝ))) continuous_re).inter
    (isClosed_le ((continuous_const (y := (3 : ℝ))).mul (continuous_im.pow 2))
      ((continuous_const (y := (1 : ℝ))).add (continuous_re.pow 2)))

theorem maps (hv : v ∈ closedRegion) : cover v ∈ half := by
  change 0 ≤ (cover v).re
  rw [(cover_parts v).1]
  exact mul_nonneg hv.1 (sub_nonneg.mpr hv.2)

theorem chord (hu : u ∈ closedRegion) (hv : v ∈ closedRegion) :
    ‖u-v‖^3 ≤ 2*‖cover u - cover v‖ := by
  have he : ‖u-v‖^2 ≤ 2 * (1+u^2+u*v+v^2).re := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [sub_re,sub_im,pow_two,add_re,one_re,mul_re]
    nlinarith [hu.2,hv.2,mul_nonneg hu.1 hv.1]
  rw [show cover u-cover v = (u-v)*(1+u^2+u*v+v^2) by unfold cover;ring,
    norm_mul,show ‖u-v‖^3 = ‖u-v‖ * ‖u-v‖^2 by ring,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm _) (by norm_num))) (norm_nonneg _)

theorem injective : InjOn cover closedRegion := by
  intro u hu v hv e
  have h := chord hu hv
  rw [e,sub_self,norm_zero,mul_zero] at h
  by_contra hn
  exact (pow_pos (norm_sub_pos_iff.mpr hn) 3).not_ge h

theorem interior_solution (hu : 0 < u.re) :
    solve u ∈ closedRegion ∧ cover (solve u) = u := by
  obtain ⟨hv,he⟩ := solves (show u ∈ base from Or.inl hu)
  rw [← he,(cover_parts _).1] at hu
  exact ⟨⟨hv.1.le,le_of_lt (sub_pos.mp (pos_of_mul_pos_right hu hv.1.le))⟩,he⟩

end LeanLibrary.CubicClosure
