module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem shift_germ {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a : ℂ} {m : ℕ}
    (hn : ∀ᶠ z in 𝓝 a, z ∈ P.region ∧ P.coord z + m ∈ band P.width) :
    ∀ᶠ z in 𝓝 a, project P (f^[m] z) = project P z := by
  -- BEGIN PROOF
  filter_upwards [hn] with z hz
  exact translate_projects P ((strip_orbit P hz.1 hz.2).2 m le_rfl) (project_fiber P _ _)
  -- END PROOF

end LeanLibrary.TransitionGerm
