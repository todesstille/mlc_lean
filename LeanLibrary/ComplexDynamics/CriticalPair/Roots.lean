module

public import LeanLibrary.ComplexDynamics.CriticalPair.Sheet

/-! The primary and companion cubic roots, with the branch point retained. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

def firstRoot (y : ℂ) := up y / (1 + cubic y)
def secondRoot (y : ℂ) := companion (firstRoot y)

theorem denom (hy : sectorImage y) : 1 + cubic y ≠ 0 := by
  intro he
  apply hy.small.1
  rw [← hy.model,model,he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

theorem first_square (hy : sectorImage y) : firstRoot y ^ 2 = cubic y := by
  rw [firstRoot,div_pow,up_sq,div_eq_iff (pow_ne_zero 2 (denom hy))]
  exact hy.model.symm

theorem first_cover (hy : sectorImage y) : cover (firstRoot y) = up y := by
  rw [cover,pow_succ,first_square hy,firstRoot]
  have hn := denom hy
  field_simp
  ring

theorem first_mem (hy : y ∈ band) : firstRoot y ∈ patch := by
  have hh := up_pos (band_allowed hy).slit
  rw [← first_cover hy.1] at hh
  refine ⟨?_,hh⟩
  have hm := main_disk hy.1
  rw [← first_square hy.1,norm_pow,norm2] at hm
  rw [(cover_parts _).2] at hh
  exact pos_of_mul_pos_left hh (by linarith [sq_nonneg (firstRoot y).re])

theorem second_mem (hy : y ∈ band) : secondRoot y ∈ patch := companion_mem (first_mem hy)

theorem second_cover (hy : sectorImage y) : cover (secondRoot y) = up y := by
  rw [secondRoot,companion_eq,first_cover hy]

theorem companion_fixed (hv : v ∈ patch) :
    companion v = v ↔ v^2 = sourcePoint := by
  constructor
  · intro he
    have hh := companion_relation v
    rw [he] at hh
    rw [sourcePoint];linear_combination 1/3*hh
  · intro he
    have hp : (companion v-v)*(companion v+v+v) = 0 := by
      rw [sourcePoint] at he
      linear_combination companion_relation v - 3*he
    have hn : companion v+v+v ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      rw [add_im,add_im,zero_im] at hh
      linarith [(companion_mem hv).1,hv.1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)

theorem roots_match (hy : y ∈ band) : secondRoot y ^ 2 = cubic y ↔ y = criticalValue := by
  rw [← first_square hy.1]
  have hv := first_mem hy
  have he : secondRoot y ^ 2 = firstRoot y ^ 2 ↔ companion (firstRoot y) = firstRoot y := by
    refine ⟨fun h => ?_,fun h => congrArg (fun z : ℂ => z^2) h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact h
    have hh := (second_mem hy).1
    rw [h,neg_im] at hh
    linarith [hv.1]
  rw [he,companion_fixed hv,first_square hy.1]
  exact ⟨fun h => by rw [← hy.1.model,h];norm_num [model,sourcePoint,criticalValue],
    fun h => by rw [h,cubic_value]⟩

theorem first_analytic (hy : y ∈ band) (hn : y ≠ criticalValue) :
    AnalyticAt ℂ firstRoot y :=
  (up_analytic (band_allowed hy).slit).div
    (analyticAt_const.add (cubic_analytic _ (hy.1.window hn).1)) (denom hy.1)

theorem second_analytic (hy : y ∈ band) (hn : y ≠ criticalValue) :
    AnalyticAt ℂ secondRoot y :=
  (companion_analytic _ (first_mem hy)).comp (first_analytic hy hn)

theorem first_continuous : ContinuousOn firstRoot band := by
  intro y hy
  exact (up_analytic (band_allowed hy).slit).continuousAt.continuousWithinAt.div
    (continuousWithinAt_const.add (band_continuous y hy)) (denom hy.1)

theorem second_continuous : ContinuousOn secondRoot band :=
  companion_analytic.continuousOn.comp first_continuous (fun _ hy => first_mem hy)

theorem first_source (hy : y ∈ band) : cubic y ∈ domainV := by
  rw [← first_square hy.1]
  exact patch_source (first_mem hy) (by rw [first_cover hy.1,up_sq];exact band_allowed hy)

theorem second_source (hy : y ∈ band) : secondRoot y ^ 2 ∈ domainV :=
  patch_source (second_mem hy) (by rw [second_cover hy.1,up_sq];exact band_allowed hy)

end LeanLibrary.CriticalPair
