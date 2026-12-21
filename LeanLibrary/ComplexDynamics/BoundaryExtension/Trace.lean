module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem image_trace {p : ℕ} (b : ℂ) (hp : 0 < p) :
    (fun w : ℂ × ℂ => (w.1,value p w)) '' sheet p b = traceSet p b := by
  -- BEGIN PROOF
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hatt : Attracts p w.1 w.2 := ⟨hp, hw.2.1, by
      simpa only [disk, mem_ball, dist_zero_right] using hw.2.2⟩
    exact ⟨w.1, hw.1, Prod.ext rfl (mu_eq hatt)⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨z, hz⟩ := connectedComponentIn_subset (locus p) b hc
    have hmark : (c,z) ∈ marked p disk :=
      ⟨hz.period, by simpa only [disk, mem_ball, dist_zero_right] using hz.attracting⟩
    exact ⟨(c,z), ⟨hc, hmark⟩, Prod.ext rfl (mu_eq hz).symm⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
