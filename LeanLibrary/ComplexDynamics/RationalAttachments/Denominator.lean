module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Defs

public section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem forced_denominator {n q : ℕ} {H S : Set ℂ} {θ : ℚ} {c : ℂ}
    (h : IsComponent n H) (g : IsComponent q S) (hlt : n < q)
    (hs : IsSatelliteRoot n H S θ c) : q = n * θ.den := by
  -- BEGIN PROOF
  obtain ⟨_, a, b, F, G, k, l, _, _, hF, _, hk, hq, hr, _, hFc, _, _⟩ :=
    contact_of_intersection h g hlt hs.1
  obtain ⟨hl, hne⟩ := unit_root hk hr
  have hclosed : l ∈ closedDisk := by simp [closedDisk, mem_closedBall, hl]
  obtain ⟨z, hz, hzval⟩ := (hF.multiplier l hclosed hne c hs.1.1).mpr hFc
  obtain ⟨_, w, ⟨hn, hwfix, _⟩, hwval⟩ := hs
  have hrot : IsPrimitiveRoot (rotation θ) θ.den := Complex.isPrimitiveRoot_exp_rat θ
  have hnz : NeutralReturn n c z := ⟨hn, by rw [← hz]; exact iterate_minimalPeriod, by rw [hzval, hl]⟩
  have hnw : NeutralReturn n c w := ⟨hn, hwfix, by
    change value n (c,w) = rotation θ at hwval
    rw [hwval]
    exact hrot.norm'_eq_one θ.den_nz⟩
  have heq : l = rotation θ := hzval.symm.trans ((same_return_value hnz hnw).trans hwval)
  exact hq.trans (congrArg (n * ·) (IsPrimitiveRoot.unique (heq ▸ hr) hrot))
  -- END PROOF

end LeanLibrary.RationalAttachments
