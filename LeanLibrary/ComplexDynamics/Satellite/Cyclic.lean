module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem cycle_multiplier {g : ℂ → ℂ} {q : ℕ} {b : ℂ}
    (hb : g^[q] b = b)
    (hd : ∀ i ≤ q, ∀ z ∈ orbit g q b, DifferentiableAt ℂ (g^[i]) z) :
    ∀ z ∈ orbit g q b, deriv (g^[q]) z = deriv (g^[q]) b := by
  -- BEGIN PROOF
  intro z hz
  obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp
    (show z ∈ (Finset.range q).image (fun n => g^[n] b) from hz)
  have hiq : i < q := Finset.mem_range.mp hi
  have hbmem : b ∈ orbit g q b :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_of_lt hiq), rfl⟩
  let j := q - i
  have hj : j ≤ q := Nat.sub_le q i
  have hji : j + i = q := Nat.sub_add_cancel hiq.le
  have hij : i + j = q := (Nat.add_comm i j).trans hji
  have hjb : g^[j] z = b := by rw [← hiz, ← iterate_add_apply, hji, hb]
  have hUV : (g^[i]) ∘ (g^[j]) = g^[q] := by rw [← iterate_add, hij]
  have hVU : (g^[j]) ∘ (g^[i]) = g^[q] := by rw [← iterate_add, hji]
  have hU : DifferentiableAt ℂ (g^[i]) (g^[j] z) := by
    rw [hjb]
    exact hd i hiq.le b hbmem
  have hV : DifferentiableAt ℂ (g^[j]) (g^[i] b) := by
    rw [hiz]
    exact hd j hj z hz
  calc
    deriv (g^[q]) z = deriv (g^[i]) b * deriv (g^[j]) z := by
      rw [← hUV, deriv_comp z hU (hd j hj z hz), hjb]
    _ = deriv (g^[j]) z * deriv (g^[i]) b := mul_comm _ _
    _ = deriv (g^[q]) b := by
      rw [← hVU, deriv_comp b hV (hd i hiq.le b hbmem), hiz]
  -- END PROOF

end LeanLibrary.Satellite
