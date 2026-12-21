module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem return_on_divisor {d r : ℕ} {c z : ℂ} (hd : 0 < d)
    (hf : (quadraticMap c)^[d] z = z) (hr : value d (c,z) ^ r = 1) :
    (quadraticMap c)^[d*r] z = z ∧ value (d*r) (c,z) = 1 := by
  -- BEGIN PROOF
  obtain ⟨hfixed, hvalue⟩ := period_power hd (show d ∣ d * r from ⟨r, rfl⟩) hf
  exact ⟨hfixed, by rw [hvalue, Nat.mul_div_cancel_left _ hd, hr]⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
