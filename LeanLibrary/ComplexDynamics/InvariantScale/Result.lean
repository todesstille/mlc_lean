module

public import LeanLibrary.ComplexDynamics.InvariantScale.Band
public import LeanLibrary.ComplexDynamics.InvariantScale.Membership
public import LeanLibrary.ComplexDynamics.InvariantScale.Continuity
public import LeanLibrary.ComplexDynamics.InvariantScale.Positive
public import LeanLibrary.ComplexDynamics.InvariantScale.Invariant
public import LeanLibrary.ComplexDynamics.InvariantScale.Event
public import LeanLibrary.ComplexDynamics.InvariantScale.Reach
public import LeanLibrary.ComplexDynamics.InvariantScale.Expression

public section
noncomputable section

namespace LeanLibrary.InvariantScale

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
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog

variable {T : ℝ} {j L : ℂ → ℂ}

theorem shift_range (hj : CollarMap T j) (h : Doubling T j L) :
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ rightPlane ∧ MapsTo (relativeShift L) (collar (T/2)) S := by
  have ht := hj.positive
  have hb : midBand T ⊆ collar T := by
    intro z hz
    obtain ⟨hu,_,hd⟩ := (band_iff ht).mp hz
    exact ⟨hu,by linarith⟩
  refine ⟨relativeShift L '' midBand T,
    (band_compact T).image_of_continuousOn ((shift_continuous h).mono hb),?_,?_⟩
  · rintro w ⟨z,hz,rfl⟩
    exact shift_right hj h (hb hz)
  · intro z hz
    obtain ⟨n,hn⟩ := depth_event (T := T) hz.1
    exact reach_band (fun _ hw => shift_square h hw)
      (fun _ hu hl hr => (band_iff ht).mpr ⟨hu,hl,hr⟩) hz hn

end LeanLibrary.InvariantScale
