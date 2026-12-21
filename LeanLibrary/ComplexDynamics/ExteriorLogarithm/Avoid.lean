module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion

theorem numerator_nonzero {c x : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (hx : x ∈ filled c)
    (he : ∀ z ∈ puncturedBall, numerator g x z = (externalPoint g z - x)*z)
    (ho : ∀ w ∈ outside c, w ∉ filled c) :
    0 ∉ numerator g x '' unitBall := by
  -- BEGIN PROOF
  rintro ⟨z, hz, hz0⟩
  rcases eq_or_ne z 0 with rfl | hn
  · simpa only [numerator, mul_zero, sub_zero, h.normalized, one_ne_zero] using hz0
  · have hp : z ∈ puncturedBall := ⟨hz, fun hm => hn (mem_singleton_iff.mp hm)⟩
    have hh : externalPoint g z ≠ x := by
      intro hx'
      exact ho _ (external_maps h hp) (hx'.symm ▸ hx)
    exact (mul_ne_zero (sub_ne_zero.mpr hh) hn) ((he z hp).symm.trans hz0)
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
