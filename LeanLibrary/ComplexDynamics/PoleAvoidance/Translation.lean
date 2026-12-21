module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Defs

public section

namespace LeanLibrary.PoleAvoidance

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift

theorem theta_translate {a w : ℂ} {D : ℝ} (m : ℤ) :
    w + (m : ℂ)/a ∈ theta a D ↔ w ∈ theta a D := by
  -- BEGIN PROOF
  let e := Homeomorph.addRight ((m : ℂ)/a)
  let S := ((⋃ n : ℤ, ball ((n : ℂ)/a) D)ᶜ : Set ℂ)
  have he : e ⁻¹' S = S := by
    ext z
    change z + (m : ℂ)/a ∈ S ↔ z ∈ S
    simp only [S, mem_compl_iff, mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
    constructor
    · intro h n
      simpa only [Int.cast_add, add_div, add_sub_add_right_eq_sub] using h (n+m)
    · intro h n
      have hh : z + (m : ℂ)/a - (n : ℂ)/a = z - ((n-m : ℤ) : ℂ)/a := by
        rw [Int.cast_sub, sub_div]
        ring
      rw [hh]
      exact h (n-m)
  change w ∈ e ⁻¹' interior S ↔ w ∈ interior S
  rw [e.preimage_interior, he]
  -- END PROOF

end LeanLibrary.PoleAvoidance
