module

public import LeanLibrary.ComplexDynamics.FatouStrip.Band
public import LeanLibrary.ComplexDynamics.FatouStrip.Unit
public import LeanLibrary.ComplexDynamics.FatouStrip.Regular
public import LeanLibrary.ComplexDynamics.FatouStrip.Inverse
public import LeanLibrary.ComplexDynamics.FatouStrip.Contact
public import LeanLibrary.ComplexDynamics.FatouStrip.Seed
public import LeanLibrary.ComplexDynamics.FatouStrip.Local
public import LeanLibrary.ComplexDynamics.FatouStrip.Lhs
public import LeanLibrary.ComplexDynamics.FatouStrip.Rhs
public import LeanLibrary.ComplexDynamics.FatouStrip.Identity

public section
noncomputable section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

variable {f : ℂ → ℂ} {V : Set ℂ}

theorem inverse_analytic (P : PetalData f V) : AnalyticOnNhd ℂ P.inv (band P.width) :=
  inverse_holomorphic P (fun _ hz => coord_regular P hz)

theorem translation (P : PetalData f V) : Translates P := by
  obtain ⟨z,hz,hf⟩ := petal_contact P
  have ha := inverse_analytic P
  have hl := left_analytic P ha (fun {_} hw => (band_one.mp hw).1)
  have hr := right_analytic P ha (fun _ hw => (band_one.mp hw).2)
  exact continue_abel P (band_geometry _).2 hl hr
    (seed_in_band P hz hf (fun _ => band_one))
    (local_translation P hz hf (band_geometry _).1 ha)

end LeanLibrary.FatouStrip
