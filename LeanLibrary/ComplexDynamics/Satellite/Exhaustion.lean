module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem all_roots_simple {g : ℂ → ℂ} {q : ℕ} {c : ℂ} {R : ℝ}
    (hs : Slice g q c R) (S : Finset ℂ) (hcard : S.card = q + 1)
    (hin : (S : Set ℂ) ⊆ ball c R) (hfix : ∀ z ∈ S, g^[q] z = z) :
    (∀ z ∈ closedBall c R, g^[q] z = z ↔ z ∈ S) ∧
    ∀ z ∈ S, deriv (g^[q]) z ≠ 1 := by
  -- BEGIN PROOF
  classical
  have ha : AnalyticOnNhd ℂ (gap g q) (closedBall c R) :=
    fun z hz ↦ gap_analytic (hs.regular q le_rfl z hz)
  have hzero {z : ℂ} : z ∈ rootsIn g q c R ↔ z ∈ ball c R ∧ gap g q z = 0 :=
    ha.mem_zeroMultiset_iff hs.boundary
  have hgapzero (z : ℂ) (hz : z ∈ S) : gap g q z = 0 :=
    sub_eq_zero.mpr (hfix z hz).symm
  have hle : S.val ≤ rootsIn g q c R := by
    refine (Multiset.le_iff_subset S.nodup).mpr (fun z hz ↦ ?_)
    exact hzero.mpr ⟨hin hz, hgapzero z hz⟩
  have hroots : S.val = rootsIn g q c R := by
    apply Multiset.eq_of_le_of_card_le hle
    change (rootsIn g q c R).card ≤ S.card
    rw [hs.count, hcard]
  refine ⟨?_, ?_⟩
  · intro z hz
    refine ⟨?_, hfix z⟩
    intro hfixed
    have hgzero : gap g q z = 0 := sub_eq_zero.mpr hfixed.symm
    have hinside : z ∈ ball c R := by
      rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
      · exact mem_ball.mpr hlt
      · exact (hs.boundary z (mem_sphere.mpr heq) hgzero).elim
    have hmem := hzero.mpr ⟨hinside, hgzero⟩
    rw [← hroots] at hmem
    exact hmem
  · intro z hz
    have hclosed : z ∈ closedBall c R := ball_subset_closedBall (hin hz)
    have horder := ha.analyticOrderAt_eq_count_zeroMultiset hs.boundary hclosed
    change analyticOrderAt (gap g q) z = ↑((rootsIn g q c R).count z) at horder
    rw [← hroots, Multiset.count_eq_one_of_mem S.nodup hz, Nat.cast_one] at horder
    have hderiv : deriv (gap g q) z ≠ 0 :=
      (ha z hclosed).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp
        (by simpa only [hgapzero z hz, sub_zero] using horder)
    rw [gap_deriv (hs.regular q le_rfl z hclosed), sub_ne_zero] at hderiv
    exact hderiv.symm
  -- END PROOF

end LeanLibrary.Satellite
