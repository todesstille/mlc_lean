module

public import LeanLibrary.ComplexDynamics.NegligibleSeams.Boundary

/-! NegligibleSeams — Inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NegligibleSeams

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

/-- Pull a null set back along all regular germs, without assuming
global injectivity or properness. -/
theorem inverse_null (hs : volume S = 0) (f : ℂ → ℂ) :
    ∀ᵐ z : ℂ, AnalyticAt ℂ f z → deriv f z ≠ 0 → f z ∉ S := by
  let R := {w : ℂ | AnalyticAt ℂ f w ∧ deriv f w ≠ 0}
  have local_pull (z : R) : ∃ U : Set ℂ, IsOpen U ∧ (z:ℂ) ∈ U ∧
      ∀ᵐ w : ℂ, w ∈ U → f w ∉ S := by
    obtain ⟨g,hg⟩ := LeanLibrary.MultiplierRegularity.coordinate_of_regular z.2.1 z.2.2
    have hc := z.2.1.continuousAt.eventually hg.inverse.eventually_analyticAt
    obtain ⟨U,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp (hc.and hg.left)
    refine ⟨U,ho,hz,?_⟩
    let T := S ∩ {y | AnalyticAt ℂ g y}
    have he : volume (g '' T) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun _ hw => (hw.2.differentiableAt.restrictScalars ℝ).differentiableWithinAt)
        (measure_mono_null inter_subset_left hs)
    have ht : ∀ᵐ w : ℂ, w ∉ g '' T := by simpa [ae_iff] using! he
    filter_upwards [ht] with w hw hw' hw''
    exact hw ⟨f w,⟨hw'',(hu hw').1⟩,(hu hw').2⟩
  choose U ho hz he using local_pull
  obtain ⟨T,ht,hu⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  filter_upwards [(ae_ball_iff ht).mpr (fun x _ => he x)] with z hz' ha hb
  have hh : z ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨z,ha,hb⟩,hz _⟩
  rw [← hu] at hh
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hh
  exact hz' i hi hi'

theorem quadratic_preimage (hs : volume S = 0) (c : ℂ) :
    volume (quadraticMap c ⁻¹' S) = 0 := by
  have ht : ∀ᵐ z : ℂ, z ∉ quadraticMap c ⁻¹' S := by
    filter_upwards [inverse_null hs (quadraticMap c),(show ∀ᵐ w : ℂ, w ≠ 0 by simp [ae_iff])] with z hz hn
    refine hz ((differentiable_quadraticMap c).analyticAt _) ?_
    have he := ((hasDerivAt_id' z).pow 2).add_const c
    change deriv (fun w : ℂ => w^2+c) z ≠ 0
    simp only [Pi.pow_apply] at he
    rw [he.deriv]
    simp [hn]
  simpa [ae_iff] using! ht

theorem iterates_null (hs : volume S = 0) (c : ℂ) (n : ℕ) :
    volume ((quadraticMap c)^[n] ⁻¹' S) = 0 := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [iterate_succ,preimage_comp]
    exact quadratic_preimage ih _

end LeanLibrary.NegligibleSeams
