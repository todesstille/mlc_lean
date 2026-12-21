module

public import LeanLibrary.ComplexDynamics.DigitChart.Threshold
public import LeanLibrary.ComplexDynamics.DigitChart.Denominator
public import LeanLibrary.ComplexDynamics.DigitChart.Difference
public import LeanLibrary.ComplexDynamics.DigitChart.Square
public import LeanLibrary.ComplexDynamics.DigitChart.Analytic
public import LeanLibrary.ComplexDynamics.DigitChart.Range
public import LeanLibrary.ComplexDynamics.DigitChart.Rotation
public import LeanLibrary.ComplexDynamics.DigitChart.Univalent
public import LeanLibrary.ComplexDynamics.DigitChart.Estimate
public import LeanLibrary.ComplexDynamics.DigitChart.Chain
public import LeanLibrary.ComplexDynamics.DigitChart.Derivative
public import LeanLibrary.ComplexDynamics.DigitChart.Sector

public section
noncomputable section

namespace LeanLibrary.DigitChart

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationInverse

variable {H : Family} {b g : ℂ → ℂ} {m : ℂ} {r : ℝ}

theorem chart_of_branch (h : Branch b g r) (hr : r ≤ 1/100) (hm : Large r m) :
    Chart b g m r := by
  have hv : ∀ v ∈ ball (0 : ℂ) r, ‖v‖ ≤ 1 := by
    intro v hv
    rw [mem_ball,dist_zero_right] at hv
    linarith
  have gap := fun v hmem => large_gap hm.big (hv v hmem)
  have hy : ∀ v ∈ ball (0 : ℂ) r, fraction m v ∈ ball (0 : ℂ) (targetR r) := by
    intro v hmem
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (gap v hmem).2.2 hm.fits
  have hd := fun v hmem => fraction_error (gap v hmem).1 (gap v hmem).2.1
    (hv v hmem) (gap v hmem).2.2
  have ho := fun v hmem => chart_rotation h (hy v hmem)
  have he := fun v hmem => chart_error h (gap v hmem).1 (hy v hmem)
    (gap v hmem).2.2 (hd v hmem)
  refine ⟨?_, chart_inj ho, fun {_} hmem => chart_range h (hy _ hmem), he, ?_,
    fun v hmem => sector_margin hm (he v hmem), ho⟩
  · intro v hmem
    exact (h.analytic _ (hy v hmem)).comp (fraction_analytic (gap v hmem).2.1).1
  · intro v hmem
    obtain ⟨hne,hn,hgap⟩ := gap v hmem
    exact chart_slope h hne (hy v hmem) hgap (fraction_square hne hgap (hd v hmem))
      (chart_deriv h (hy v hmem) (fraction_analytic hn).2)

theorem uniform_chart (hr : SmallAngles r) :
    ∃ B : ℝ, ∀ H : Family, HolomorphicBase H r → ∀ m : ℂ, B < ‖m‖ →
      Chart (betaFamily H) (chi H r) m r := by
  obtain ⟨B,hB⟩ := eventually_large hr.pos
  exact ⟨B,fun _ hh m hm => chart_of_branch (beta_inverse hr hh) hr.small (hB m hm)⟩

end LeanLibrary.DigitChart
