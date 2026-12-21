module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Defs

public section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

theorem subsample {p m : ℕ} {c z : ℂ} (hm : 0 < m) (hd : p ∣ m) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto (fun i : ℕ => sample p i c) atTop (𝓝 z)) :
    Tendsto (fun i => sample m (φ i) c) atTop (𝓝 z) := by
  -- BEGIN PROOF
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (fun he => by simp [he] at hm)
  have hstrict : StrictMono (fun i => k * φ i) :=
    fun _ _ hij => Nat.mul_lt_mul_of_pos_left (hφ hij) hk
  simpa only [Function.comp_def, sample, Nat.mul_assoc] using ht.comp hstrict.tendsto_atTop
  -- END PROOF

end LeanLibrary.InteriorPeriods
