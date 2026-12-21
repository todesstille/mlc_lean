module

public import LeanLibrary.ComplexDynamics.AbelContinuation.First
public import LeanLibrary.ComplexDynamics.AbelContinuation.Later
public import LeanLibrary.ComplexDynamics.AbelContinuation.Iterate
public import LeanLibrary.ComplexDynamics.AbelContinuation.Local
public import LeanLibrary.ComplexDynamics.AbelContinuation.Analytic
public import LeanLibrary.ComplexDynamics.AbelContinuation.Common
public import LeanLibrary.ComplexDynamics.AbelContinuation.Injective
public import LeanLibrary.ComplexDynamics.AbelContinuation.Abel
public import LeanLibrary.ComplexDynamics.AbelContinuation.Restrict
public import LeanLibrary.ComplexDynamics.AbelContinuation.Normalize

public section
noncomputable section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

variable {h Φ Ψ : ℂ → ℂ} {U P : Set ℂ}

theorem backward_compatible (ha : IsAbelFatouCoordOn h Φ P) :
    Compatible h Φ (backward h Φ P) P := by
  intro z n hn
  obtain ⟨hm,hk⟩ := first_mem hn
  exact (later_hit ha hm hk).2.symm

theorem abel_extension (ha : IsAbelFatouCoordOn h Φ P)
    (hU : Absorbed h U P) (hc : Compatible h Φ Ψ P) :
    IsAbelFatouCoordOn h Ψ U := by
  refine isAbelFatouCoordOn_iff.mpr ⟨hU.domain,?_,?_,hU.invariant,?_⟩
  · intro z hz
    obtain ⟨n,hn⟩ := hU.entry z hz
    have hd := analytic_along hU n z hz
    exact local_analytic ha hn hd (local_abel_formula hc ha.isOpen hn hd.continuousAt)
  · intro z hz w hw he
    obtain ⟨n,hz',hw'⟩ := common_time ha hU hz hw
    exact common_injective ha hU hc hz hw hz' hw' he
  · intro z hz
    obtain ⟨n,hn⟩ := hU.entry z hz
    exact backward_abel ha hc hn

theorem continue_abel (ha : IsAbelFatouCoordOn h Φ P) (hU : Absorbed h U P) :
    IsAbelFatouCoordOn h (backward h Φ P) U ∧ EqOn (backward h Φ P) Φ P :=
  ⟨abel_extension ha hU (backward_compatible ha),compatible_on (backward_compatible ha)⟩

end LeanLibrary.AbelContinuation
