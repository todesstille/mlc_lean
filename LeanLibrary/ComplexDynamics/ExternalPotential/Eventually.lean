module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate

theorem large_values {g : ℂ → ℂ} {c z : ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall) :
    ∀ᶠ n in atTop, 1 < ‖externalPoint g (squareIter n z)‖ := by
  -- BEGIN PROOF
  have ht := square_iter_limit hz.1
  have he := ht.eventually ((chart_at_infinity h).2.2 1)
  filter_upwards [he] with n hn
  exact hn (by simpa only [mem_singleton_iff] using (square_iter_domain hz n).2)
  -- END PROOF

end LeanLibrary.ExternalPotential
