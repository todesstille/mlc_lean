module

public import LeanLibrary.ComplexDynamics.RepellingPath.Defs

public section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem formal_at_point {n : ℕ} {c x : ℂ} (h : Parabolic n c) (hf : UnitTime c x n) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ n = p*q ∧ minimalPeriod (quadraticMap c) x = p ∧
      IsPrimitiveRoot (value p (c,x)) q := by
  -- BEGIN PROOF
  obtain ⟨p, q, z, hp, hq, hn, hz, hr⟩ := h
  have hz' : NeutralReturn p c z :=
    ⟨hp, hz ▸ iterate_minimalPeriod, hr.norm'_eq_one hq.ne'⟩
  have hx : NeutralReturn n c x := ⟨hf.1, hf.2.1, by rw [hf.2.2, norm_one]⟩
  have hm := (same_minimal hx hz').trans hz
  have he := LeanLibrary.ComponentIntersections.same_exact_multiplier hx hz'
  rw [hm, hz] at he
  exact ⟨p, q, hp, hq, hn, hm, he.symm ▸ hr⟩
  -- END PROOF

end LeanLibrary.RepellingPath
