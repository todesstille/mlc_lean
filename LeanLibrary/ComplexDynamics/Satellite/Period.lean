module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem cycle_card {g : ℂ → ℂ} {q : ℕ} {a b : ℂ}
    (hq : 1 < q) (ha : g a = a) (hb : g^[q] b = b) (hne : b ≠ a)
    (hshort : ∀ n : ℕ, 0 < n → n < q → g^[n] b = b → b = a) :
    minimalPeriod g b = q ∧ (orbit g q b).card = q ∧ a ∉ orbit g q b ∧
      ∀ z ∈ orbit g q b, g^[q] z = z := by
  -- BEGIN PROOF
  classical
  have hp : IsPeriodicPt g q b := hb
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hpos := hp.minimalPeriod_pos hqpos
  have hperiod : minimalPeriod g b = q := by
    refine le_antisymm (hp.minimalPeriod_le hqpos) (le_of_not_gt (fun hlt ↦ ?_))
    exact hne (hshort _ hpos hlt iterate_minimalPeriod)
  refine ⟨hperiod, ?_, ?_, ?_⟩
  · have hinj : InjOn (fun i ↦ g^[i] b) (Finset.range q : Set ℕ) := by
      intro i hi j hj hij
      have hinj := iterate_injOn_Iio_minimalPeriod (f := g) (x := b)
      rw [hperiod] at hinj
      exact hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    rw [orbit, Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have hpa : minimalPeriod g a = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr ha
    have hpi := minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp hpos) i
    rw [hi, hpa, hperiod] at hpi
    exact hq.ne hpi
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hp.apply_iterate i).eq
  -- END PROOF

end LeanLibrary.Satellite
