module

public import LeanLibrary.ComplexDynamics.RayDescent.Rigidity

/-! RayDescent — Pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

def marked (c u z : ℂ) : Prop :=
  potential c 0 < potential c z ∧ upperRay c u (potential c z) = z

theorem mark_ray (hu : ‖u‖ = 1) (ha : potential c 0 < a) :
    marked c u (upperRay c u a) := by
  unfold marked
  rw [upper_height hu ha]
  exact ⟨ha,rfl⟩

theorem advance (hu : periodicDirection q u) (hz : marked c u z) :
    marked c u ((quadraticMap c)^[q] z) := by
  have he := upper_iterate hu.1 hz.1 q
  rw [hz.2,hu.2] at he
  rw [he]
  refine mark_ray hu.1 (hz.1.trans_le (le_mul_of_one_le_left ?_ ?_))
  · exact le_trans (Polynomial.dynamicalGreen_nonneg (by simp) _) hz.1.le
  exact one_le_pow₀ (by norm_num)

/-- A single continuous pullback may be given only after further forward
iteration. One genuine endpoint fixes the orientation of the whole lift. -/
theorem pullback (hu : periodicDirection q u) (hs : IsPreconnected S)
    (hf : ContinuousOn f S) (hh : ∀ t ∈ S, potential c 0 < potential c (f t))
    (hm : ∀ t ∈ S, marked c u (g t))
    (he : ∀ t ∈ S, meet c ((quadraticMap c)^[q] (f t)) (g t))
    (hx : x ∈ S) (ha : marked c u (f x)) :
    ∀ t ∈ S, marked c u (f t) := by
  let R (t : E) := upperRay c u (potential c (f t))
  have hr : ContinuousOn R S := by
    have H : ContinuousOn (fun t => (c,potential c (f t))) S :=
      continuousOn_const.prodMk ((continuous_potential c).comp_continuousOn hf)
    intro t ht
    exact (joint_upper hu.1 (c,potential c (f t)) (hh t ht)).comp_continuousWithinAt
      (f := fun t => (c,potential c (f t))) (H t ht)
  have hc : ∀ t ∈ S, R t ∈ aboveCritical c := by
    intro t ht
    change potential c 0 < potential c (upperRay c u (potential c (f t)))
    rw [upper_height hu.1 (hh t ht)]
    exact hh t ht
  have hb : ∀ t ∈ S, meet c (f t) (R t) := by
    intro t ht
    have H := he t ht
    have hl := height_eq H
    rw [quadratic_height] at hl
    have hk : (quadraticMap c)^[q] (R t) = g t := by
      unfold R
      rw [upper_iterate hu.1 (hh t ht),hu.2,hl,(hm t ht).2]
    obtain ⟨j,hj⟩ := H
    exact ⟨j+q,by rw [iterate_add_apply,iterate_add_apply,hk,hj]⟩
  have h := rigidity hs hf hr hc hb hx ha.2.symm
  exact fun t ht => ⟨hh t ht,(h ht).symm⟩

end LeanLibrary.RayDescent
