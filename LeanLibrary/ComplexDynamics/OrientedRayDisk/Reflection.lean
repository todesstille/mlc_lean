module

public import LeanLibrary.ComplexDynamics.SignedPhaseGeometry.Result

/-! Part I §4. Reflection of marked rays and confinement in the characteristic sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedRayDisk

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


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

open LeanLibrary.SignedPhaseGeometry

open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.BottcherUniqueness LeanLibrary.DiskRadical LeanLibrary.CharacteristicGap
open LeanLibrary.SectorFrontier LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn
open LeanLibrary.PrimarySectorTheorem
variable {G : ℂ → ℂ} {s l : ℝ} {U : Set ℂ} {q : ℂ}

open LeanLibrary.SectorReflection

theorem reflection (h : ExternalSeries c G) : ExternalSeries (conj c) (mirror G) := by
  have hc : ∀ z ∈ unitBall, conj z ∈ unitBall := by
    intro z hz
    rw [unitBall,mem_ball_zero_iff,norm_conj]; exact mem_ball_zero_iff.mp hz
  have hd : DifferentiableOn ℂ (mirror G) unitBall := by
    intro z hz
    have hh := reflected_derivative (h.analytic _ (hc _ hz)).differentiableAt.hasDerivAt
    rw [starRingEnd_self_apply] at hh
    exact hh.differentiableAt.differentiableWithinAt
  refine ⟨hd.analyticOnNhd isOpen_ball,?_,?_,?_⟩
  · simp [mirror,h.normalized]
  · intro z hz
    rw [mirror,norm_conj];exact h.bound _ (hc _ hz)
  intro z hz
  simpa only [mirror,map_pow,map_sub,map_mul,starRingEnd_self_apply] using
    congrArg (fun x : ℂ => conj x) (h.equation _ (hc _ hz))

theorem face_continuous (α : ℚ) : Continuous (face α) := by
  unfold face
  by_cases h : α.num=1
  · simp only [h,ite_true]; exact continuous_id
  simpa only [h,ite_false] using continuous_conj

theorem face_unit (α : ℚ) (hu : ‖u‖=1) : ‖face α u‖ = 1 := by
  unfold face;split <;> simp [hu]

theorem face_involutive (α : ℚ) : Involutive (face α) := by
  intro z
  unfold face
  split <;> simp

theorem face_iterate (α : ℚ) (c z : ℂ) (i : ℕ) :
    face α ((quadraticMap c)^[i] z) = (quadraticMap (face α c))^[i] (face α z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    unfold quadraticMap face; split <;> simp

theorem face_ray (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (α : ℚ) (hs : 0 < s) :
    face α (dynRay (seriesAt c) u s) = dynRay (seriesAt (face α c)) (face α u) s := by
  unfold face
  split
  · rfl
  have ht := unique_rays (reflection (chosen_chart hc).toExternalSeries)
    (chosen_chart (SignedPrimarySize.in_mirror hc)).toExternalSeries
    (show ‖conj u‖ = 1 by rw [norm_conj,hu])
  rw [← ht (show s ∈ Ioi 0 from hs)]
  simp only [dynRay,externalPoint,radiusPoint,mirror,map_div₀,map_mul,conj_ofReal,starRingEnd_self_apply]

theorem face_lands (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (α : ℚ)
    (h : Lands (seriesAt c) u z) : Lands (seriesAt (face α c)) (face α u) (face α z) := by
  apply ((face_continuous α).continuousAt.tendsto.comp h).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact face_ray hc hu α hs

end LeanLibrary.OrientedRayDisk
