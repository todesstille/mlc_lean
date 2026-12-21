module

public import LeanLibrary.ComplexDynamics.ParabolicRoots.Defs

public section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

theorem satellite_criterion {n : ℕ} {S : Set ℂ} {c : ℂ} (h : IsRoot n S c)
    {p k : ℕ} {z : ℂ} (hp : 0 < p) (hk : 0 < k) (he : n = p*k)
    (hz : minimalPeriod (quadraticMap c) z = p)
    (hr : IsPrimitiveRoot (value p (c,z)) k) : IsSatellite n S ↔ 1 < k := by
  -- BEGIN PROOF
  obtain ⟨⟨b, hb, rfl⟩, hc, _⟩ := h
  have hn : 0 < n := he.symm ▸ Nat.mul_pos hp hk
  constructor
  · intro hsat
    by_contra! hsmall
    have hk1 : k = 1 := by omega
    have hnp : n = p := by simpa only [hk1, Nat.mul_one] using he
    have hv : value p (c, z) = 1 := IsPrimitiveRoot.one_right_iff.mp (hk1 ▸ hr)
    obtain ⟨d, K, hd, ⟨a, ha, rfl⟩, w, hw₁, hw₂⟩ := hsat
    obtain ⟨u, hu⟩ := ha
    obtain ⟨F, hF⟩ := extension hu.pos ⟨u, hu⟩
    obtain ⟨G, hG⟩ := extension hn hb
    have ht : Touch d n a b w := ⟨hw₁, hw₂⟩
    have hw : G 1 = w := (ordered_contact hu.pos hd hF hG ht).1
    have hreal : Realizes n c 1 := hnp.symm ▸ (show Realizes p c 1 from ⟨z, hz, hv⟩)
    have hGc : G 1 = c := parameter_eq hn hG hc.1 (by simp [closedDisk]) hreal
    have hedge : c ∈ frontier (region d a) :=
      (hw.symm.trans hGc) ▸ (distinct_edges ht (fun h => hd.ne h.1)).1
    exact hd.ne ((primitive_exclusion hp hz hv hu.pos hF hedge).trans hnp.symm)
  · intro hk'
    obtain ⟨a, F, ha, hF, hFc⟩ := neutral_component hp (unit_root hk' hr).1 ⟨z, hz, rfl⟩
    have hlt : p < n := by
      calc
        p = p * 1 := (Nat.mul_one p).symm
        _ < p * k := Nat.mul_lt_mul_of_pos_left hk' hp
        _ = n := he.symm
    have hca : c ∈ frontier (region p a) := hFc ▸ boundary_image hF (unit_root hk' hr).1
    exact ⟨p, region p a, hlt, ⟨a, ha, rfl⟩, c, hca.1, hc.1⟩
  -- END PROOF

end LeanLibrary.ParabolicRoots
