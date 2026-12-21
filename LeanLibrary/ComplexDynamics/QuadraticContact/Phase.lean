module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem phase_mod_period {g : ℂ → ℂ} {a : ℂ} {k l m : ℕ}
    (hg : Continuous g) (hk : phase g a m k) (hl : phase g a m l) :
    k % minimalPeriod g a = l % minimalPeriod g a := by
  -- BEGIN PROOF
  have compare (i j : ℕ) (hij : i ≤ j) (hi : phase g a m i) (hj : phase g a m j) :
      i ≡ j [MOD minimalPeriod g a] := by
    have hshift : Tendsto (fun n : ℕ => g^[j - i] (g^[m * n + i] 0))
        atTop (𝓝 (g^[j - i] a)) :=
      (hg.iterate (j - i)).continuousAt.tendsto.comp hi
    have hperiod : IsPeriodicPt g (j - i) a := by
      refine tendsto_nhds_unique_of_forall hshift hj fun n => ?_
      rw [← iterate_add_apply, show j - i + (m * n + i) = m * n + j by omega]
    exact (Nat.modEq_iff_dvd' hij).mpr hperiod.minimalPeriod_dvd
  rcases le_total k l with hkl | hlk
  · exact compare k l hkl hk hl
  · exact (compare l k hlk hl hk).symm
  -- END PROOF

end LeanLibrary.QuadraticContact
