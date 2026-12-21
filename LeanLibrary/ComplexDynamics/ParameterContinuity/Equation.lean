module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Defs

public section

namespace LeanLibrary.ParameterContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate

theorem critical_limit_eq {b : ℕ → ℂ} {c z : ℂ} (hb : Tendsto b atTop (𝓝 c))
    (he : ∀ᶠ n in atTop, b n ∈ escapingParameters)
    (hz : Tendsto (fun n => criticalCoord (b n)) atTop (𝓝 z))
    (hm : z ∈ puncturedBall) : highPoint c (basinSeries c) z = c := by
  -- BEGIN PROOF
  have hn := basin_moving (a := fun n => criticalCoord (b n)) hb hz hm.1
  have hr := (Complex.continuous_ofReal.comp continuous_basin_radius).continuousAt.tendsto.comp hb
  have hd : (basinRadius c : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (basin_range c).1.ne') (mem_singleton_iff.not.mp hm.2)
  have ht := hn.div (hr.mul hz) hd
  have hh : b =ᶠ[atTop]
      (fun n => highPoint (b n) (basinSeries (b n)) (criticalCoord (b n))) :=
    he.mono fun _ hk => (critical_data hk).2.symm
  exact tendsto_nhds_unique ht (hb.congr' hh)
  -- END PROOF

end LeanLibrary.ParameterContinuity
