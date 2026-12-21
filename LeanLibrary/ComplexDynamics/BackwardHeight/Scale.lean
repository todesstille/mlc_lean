module

public import LeanLibrary.ComplexDynamics.BackwardHeight.Defs

public section

namespace LeanLibrary.BackwardHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier

theorem rescale_interval {s D t : ℝ} (hs : 0 < s) (hd : 1 < D) {n : ℕ}
    (ht : t ∈ Icc (s/D^(n+1)) (D*(s/D^(n+1)))) :
    0 < t ∧ t ≤ s ∧ D*t ∈ Icc (s/D^n) (D*(s/D^n)) := by
  -- BEGIN PROOF
  have hD : 0 < D := zero_lt_one.trans hd
  have he : D * (s / D ^ (n + 1)) = s / D ^ n := by
    rw [pow_succ]
    field_simp [hD.ne']
  have ht' : t ≤ s / D ^ n := ht.2.trans_eq he
  refine ⟨(div_pos hs (pow_pos hD _)).trans_le ht.1,
    ht'.trans (div_le_self hs.le (one_le_pow₀ hd.le)), ?_⟩
  exact ⟨he ▸ mul_le_mul_of_nonneg_left ht.1 hD.le, mul_le_mul_of_nonneg_left ht' hD.le⟩
  -- END PROOF

end LeanLibrary.BackwardHeight
