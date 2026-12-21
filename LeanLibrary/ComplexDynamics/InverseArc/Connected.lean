module

public import LeanLibrary.ComplexDynamics.InverseArc.Defs

public section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

theorem branch_propagates {S U K : Set ℂ} (hs : IsPreconnected S) (ho : IsOpen U) (hk : IsClosed K)
    (hi : K ⊆ U) (hn : (S ∩ U).Nonempty) (he : S ∩ U ⊆ K) : S ⊆ K := by
  -- BEGIN PROOF
  have hcover : S ⊆ U ∪ Kᶜ := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact Or.inl (hi hzK)
    · exact Or.inr hzK
  intro z hz
  by_contra hzk
  obtain ⟨w, hwS, hwU, hwK⟩ := hs U Kᶜ ho hk.isOpen_compl hcover hn ⟨z, hz, hzk⟩
  exact hwK (he ⟨hwS, hwU⟩)
  -- END PROOF

end LeanLibrary.InverseArc
