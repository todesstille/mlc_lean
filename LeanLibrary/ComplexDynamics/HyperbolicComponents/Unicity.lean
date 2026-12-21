module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem same_period {p q : ℕ} {c z w : ℂ} (hz : Attracts p c z) (hw : Attracts q c w)
    (hj : ∃ j < p, w = (quadraticMap c)^[j] z) :
    p = q := by
  -- BEGIN PROOF
  obtain ⟨j, _, rfl⟩ := hj
  have hper : z ∈ periodicPts (quadraticMap c) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (hz.period.symm ▸ hz.pos)
  exact hz.period.symm.trans ((minimalPeriod_apply_iterate hper j).symm.trans hw.period)
  -- END PROOF

end LeanLibrary.HyperbolicComponents
