module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Regular
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Reciprocal
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Chart
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Open
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Inversion
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Cover
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Pole
public import LeanLibrary.ComplexDynamics.ExternalInfinity.Holomorphic

public section
noncomputable section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

variable {c : ℂ} {g : ℂ → ℂ}

theorem chart_at_infinity (h : ExternalSeries c g) :
    smallChart g ∧ coversLarge g ∧ tendsLarge g := by
  have ha := h.analytic 0 (by simp [unitBall])
  obtain ⟨hi,hd⟩ := inverse_regular ha h.normalized
  exact ⟨chart_of_regular hi hd (reciprocal_external g),
    cover_by_inverse (reciprocal_external g) (large_inverse (inverse_image_nhds hi hd)),
    pole_at_zero ha.continuousAt h.normalized⟩

end LeanLibrary.ExternalInfinity
