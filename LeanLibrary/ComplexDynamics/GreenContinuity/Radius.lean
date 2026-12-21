module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem radii_continuous (h : Continuous (fun p : ℂ × ℂ => potential p.1 p.2)) :
    Continuous parameterHeight ∧ Continuous basinRadius ∧ Continuous scaledParameter := by
  -- BEGIN PROOF
  have hdiag : Continuous (fun c : ℂ => (c, c)) := continuous_id.prodMk continuous_id
  have hzero : Continuous (fun c : ℂ => (c, (0 : ℂ))) := continuous_id.prodMk continuous_const
  have h₁ := h.comp' hdiag
  have h₂ := h.comp' hzero
  change Continuous parameterHeight at h₁
  change Continuous (fun c : ℂ => potential c 0) at h₂
  have he := Real.continuous_exp.comp' h₂.neg
  change Continuous basinRadius at he
  have hcast := Complex.continuous_ofReal.comp' he
  exact ⟨h₁, he, continuous_id.mul (hcast.pow 2)⟩
  -- END PROOF

end LeanLibrary.GreenContinuity
