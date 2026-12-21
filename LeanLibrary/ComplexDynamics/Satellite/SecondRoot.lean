module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem exists_other_root {g : ℂ → ℂ} {q : ℕ} {c a : ℂ} {R : ℝ}
    (hq : 1 < q) (hs : Slice g q c R) (ha : a ∈ ball c R)
    (hfix : g a = a) (hd : deriv g a ^ q ≠ 1) :
    ∃ b ∈ ball c R, g^[q] b = b ∧ b ≠ a := by
  -- BEGIN PROOF
  classical
  have hac := ball_subset_closedBall ha
  have hg : AnalyticAt ℂ g a := by
    simpa only [Function.iterate_one] using hs.regular 1 hq.le a hac
  have hiter : deriv (g^[q]) a = deriv g a ^ q :=
    (HasDerivAt.iterate a hg.differentiableAt.hasDerivAt hfix q).deriv
  have hzero : gap g q a = 0 := sub_eq_zero.mpr ((IsFixedPt.iterate hfix q).symm)
  have hgap : AnalyticOnNhd ℂ (gap g q) (closedBall c R) :=
    fun z hz => gap_analytic (hs.regular q le_rfl z hz)
  have hgap' : deriv (gap g q) a ≠ 0 := by
    rw [gap_deriv (hs.regular q le_rfl a hac), hiter, sub_ne_zero]
    exact Ne.symm hd
  have horder := (hgap a hac).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hgap'
  have hcount : (rootsIn g q c R).count a = 1 := by
    apply ENat.coe_inj.mp
    rw [Nat.cast_one, ← horder]
    exact (hgap.analyticOrderAt_eq_count_zeroMultiset hs.boundary hac).symm
  have hmem : a ∈ rootsIn g q c R := (hgap.mem_zeroMultiset_iff hs.boundary).mpr ⟨ha, hzero⟩
  have hcard : 0 < ((rootsIn g q c R).erase a).card := by
    rw [Multiset.card_erase_of_mem hmem, hs.count, Nat.pred_succ]
    exact (Nat.zero_lt_one.trans hq)
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hne : a ∉ (rootsIn g q c R).erase a := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, hcount, Nat.sub_self]
  obtain ⟨hb_ball, hb_zero⟩ :=
    (hgap.mem_zeroMultiset_iff hs.boundary).mp (Multiset.mem_of_mem_erase hb)
  exact ⟨b, hb_ball, (sub_eq_zero.mp hb_zero).symm, fun h => hne (h ▸ hb)⟩
  -- END PROOF

end LeanLibrary.Satellite
