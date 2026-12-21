module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem transfer_height {φ h : ℂ → ℂ} {w z : ℂ} (hf : EqOn (h ∘ φ) model domainV)
    (hm : diskParam z ∈ domainV) (hw : φ (diskParam z) = w)
    (ho : -model (diskParam z) / 2 = output z) :
    height (h w) = ((output z)⁻¹).re := by
  -- BEGIN PROOF
  have he : h (φ (diskParam z)) = model (diskParam z) := hf hm
  rw [hw] at he
  rw [height, he, ho]
  -- END PROOF

end LeanLibrary.CriticalPetal
