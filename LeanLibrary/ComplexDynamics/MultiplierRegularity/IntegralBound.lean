module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem mass_bound {D S : Set ℂ} {H : ℂ → ℂ} {b : ℝ}
    (hd : IsCompact D) (hs : MeasurableSet S) (hc : ContinuousOn H D)
    (hb : ∀ w ∈ D, ‖H w‖ ≤ b) :
    mass H (D \ S) ≤ volume.real (D \ S) * b := by
  -- BEGIN PROOF
  have hmeas : MeasurableSet (D \ S) := hd.measurableSet.diff hs
  have hH : IntegrableOn (fun w => ‖H w‖) (D \ S) volume :=
    (hc.norm.integrableOn_compact hd).mono_set sdiff_subset
  have hb' : IntegrableOn (fun _ => b) (D \ S) volume :=
    integrableOn_const (measure_ne_top_of_subset sdiff_subset hd.measure_ne_top)
  have hle := setIntegral_mono_on hH hb' hmeas (fun w hw => hb w hw.1)
  rw [setIntegral_const, smul_eq_mul] at hle
  exact hle
  -- END PROOF

end LeanLibrary.MultiplierRegularity
