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

theorem shift_nearby {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {a y : ℂ} {m : ℕ}
    (ha : LeftPoint P a) (hy : y ∈ P.region) (hm : Shift P a y m) :
    ∀ᶠ z in 𝓝 a, z ∈ P.region ∧ P.coord z + m ∈ band P.width := by
  -- BEGIN PROOF
  have hw : P.coord a + m ∈ band P.width := hm.1 ▸ P.maps hy
  have hc : ContinuousAt (fun z ↦ P.coord z + (m : ℂ)) a :=
    (P.holomorphic a ha.1).continuousAt.add continuousAt_const
  exact (P.openRegion.eventually_mem ha.1).and
    (hc.eventually_mem ((band_geometry P.width).1.mem_nhds hw))
  -- END PROOF

end LeanLibrary.TransitionGerm
