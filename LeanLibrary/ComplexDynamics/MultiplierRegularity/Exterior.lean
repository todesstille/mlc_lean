module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem exterior_mass {H : ℂ → ℂ} {P : Set ℂ} {c y : ℂ} {R : ℝ}
    (hf : P.Finite) (hc : ContinuousOn H Pᶜ) (hy : y ∉ P) (hn : H y ≠ 0)
    (hi : ‖y‖ < R) (ho : R < ‖quadraticMap c y‖) :
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ Pᶜ ∧ B ⊆ closedBall 0 R ∧
      Disjoint (quadraticMap c ⁻¹' closedBall 0 R) B ∧ 0 < mass H B := by
  -- BEGIN PROOF
  have hnoPole : Pᶜ ∈ 𝓝 y := hf.isClosed.isOpen_compl.mem_nhds hy
  have hinside : ∀ᶠ w in 𝓝 y, ‖w‖ < R :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds hi)
  have houtside : ∀ᶠ w in 𝓝 y, R < ‖quadraticMap c w‖ :=
    (continuous_norm.comp (differentiable_quadraticMap c).continuous).continuousAt.eventually
      (Ioi_mem_nhds ho)
  have hpos : 0 < ‖H y‖ := norm_pos_iff.mpr hn
  have hlower : ∀ᶠ w in 𝓝 y, ‖H y‖ / 2 < ‖H w‖ :=
    (hc.continuousAt hnoPole).norm.eventually (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.Eventually.and (show ∀ᶠ w in 𝓝 y, w ∈ Pᶜ from hnoPole)
      (hinside.and (houtside.and hlower)))
  have hcompact := isCompact_closedBall y r
  have hsub : closedBall y r ⊆ Pᶜ := fun _ hw => (hball hw).1
  refine ⟨closedBall y r, hcompact, hsub, ?_, ?_, ?_⟩
  · intro w hw
    rw [mem_closedBall, dist_zero_right]
    exact (hball hw).2.1.le
  · refine Set.disjoint_left.mpr ?_
    intro w hw hB
    have hle : ‖quadraticMap c w‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using
        (show quadraticMap c w ∈ closedBall 0 R from hw)
    exact (not_lt_of_ge hle) (hball hB).2.2.1
  · have hconst : IntegrableOn (fun _ : ℂ => ‖H y‖ / 2) (closedBall y r) :=
      continuousOn_const.integrableOn_compact hcompact
    have hnorm : IntegrableOn (fun w => ‖H w‖) (closedBall y r) :=
      (hc.mono hsub).norm.integrableOn_compact hcompact
    calc
      0 < ∫ _ in closedBall y r, ‖H y‖ / 2 := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos
          (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume y hr).ne' hcompact.measure_ne_top)
          (half_pos hpos)
      _ ≤ mass H (closedBall y r) :=
        setIntegral_mono_on hconst hnorm hcompact.measurableSet fun _ hw => (hball hw).2.2.2.le
  -- END PROOF

end LeanLibrary.MultiplierRegularity
