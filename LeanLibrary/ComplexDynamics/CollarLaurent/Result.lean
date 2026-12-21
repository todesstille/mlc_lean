module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Radius
public import LeanLibrary.ComplexDynamics.CollarLaurent.Band
public import LeanLibrary.ComplexDynamics.CollarLaurent.Series
public import LeanLibrary.ComplexDynamics.CollarLaurent.Split
public import LeanLibrary.ComplexDynamics.CollarLaurent.Mirror
public import LeanLibrary.ComplexDynamics.CollarLaurent.Exterior

public section
noncomputable section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem split_collar {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (ht : r < 1)
    (hf : DifferentiableOn ℂ F (outerBand r)) :
    ∃ P N : ℂ → ℂ, SplitOn F P N r := by
  have hb := annulus_eq r unit_extended
  obtain ⟨a,ha⟩ := circle_series hr ht (by rw [hb]; exact hf)
  exact ⟨_,_,split_from_series hr ht unit_extended hb ha⟩

end LeanLibrary.CollarLaurent
