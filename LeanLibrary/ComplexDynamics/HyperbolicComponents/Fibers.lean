module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem project_marked {p : ℕ} {K : Set ℂ} (hp : 0 < p) (hK : K ⊆ disk)
    (hm : ∀ c z : ℂ, Attracts p c z → mu p c = value p (c,z)) :
    Prod.fst '' marked p K = locus p ∩ mu p ⁻¹' K := by
  -- BEGIN PROOF
  ext c
  constructor
  · rintro ⟨⟨a, z⟩, hw, rfl⟩
    have hz : Attracts p a z := ⟨hp, hw.1,
      by simpa only [disk, mem_ball, dist_zero_right] using hK hw.2⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    change mu p a ∈ K
    rw [hm a z hz]
    exact hw.2
  · rintro ⟨⟨z, hz⟩, hmu⟩
    refine ⟨(c, z), ⟨hz.period, ?_⟩, rfl⟩
    rw [← hm c z hz]
    exact hmu
  -- END PROOF

end LeanLibrary.HyperbolicComponents
