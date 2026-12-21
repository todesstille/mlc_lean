module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem count_directions {ν : ℕ} {A : ℂ} (hν : 0 < ν) (ha : A ≠ 0) :
    ∃ U : Finset ℂ, U.card = ν ∧ ∀ u ∈ U, direction ν A u := by
  -- BEGIN PROOF
  classical
  let K : ℂ := -(ν : ℂ) * A
  have hK : K ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hν.ne')) ha
  let u₀ : ℂ := exp (-(log K / (ν : ℂ)))
  have hu₀ : u₀ ≠ 0 := Complex.exp_ne_zero _
  have hpow : u₀ ^ ν = K⁻¹ := chart_power hK hν
  have hinj : Injective (fun ω : ℂ => u₀ * ω) := fun _ _ h => mul_left_cancel₀ hu₀ h
  refine ⟨(Polynomial.nthRootsFinset ν (1 : ℂ)).image (fun ω => u₀ * ω), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj.injOn]
    exact (Complex.isPrimitiveRoot_exp ν hν.ne').card_nthRootsFinset
  · intro u hu
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hu
    have hωpow := (Polynomial.mem_nthRootsFinset hν (1 : ℂ)).mp hω
    have hωne : ω ≠ 0 := by
      intro hz
      rw [hz, zero_pow hν.ne'] at hωpow
      exact zero_ne_one hωpow
    refine ⟨mul_ne_zero hu₀ hωne, ?_⟩
    change K * (u₀ * ω) ^ ν = 1
    rw [mul_pow, hpow, hωpow, mul_one, mul_inv_cancel₀ hK]
  -- END PROOF

end LeanLibrary.QuadraticContact
