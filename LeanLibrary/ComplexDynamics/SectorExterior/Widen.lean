module

public import LeanLibrary.ComplexDynamics.SectorExterior.Defs

public section

namespace LeanLibrary.SectorExterior

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer

theorem external_witness {U E : Set ℂ} {F : ℂ → ℝ} {x y : ℂ}
    (hs : IsPreconnected ({x}ᶜ : Set ℂ)) (ho : IsOpen E) (hn : ∃ w ∈ E, w ≠ x)
    (hi : ∀ z, z ≠ x → z ∉ E → z ∈ U)
    (hl : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, w ∈ U ∧ F w = F z)
    (hy : y ∈ U) (hne : y ≠ x) :
    ∃ z ∈ E, z ∈ U ∧ F z = F y := by
  -- BEGIN PROOF
  classical
  by_contra hno
  let P (z : ℂ) : Prop := z ∈ U ∧ F z = F y
  have hfalse (z : ℂ) (hz : z ∈ E) : ¬ P z := fun hP => hno ⟨z, hz, hP⟩
  have hlocal : ∀ z ∈ ({x}ᶜ : Set ℂ), ∀ᶠ w in 𝓝[({x}ᶜ : Set ℂ)] z, P z ↔ P w := by
    intro z hz
    by_cases hzE : z ∈ E
    · have hnear : ∀ᶠ w in 𝓝[({x}ᶜ : Set ℂ)] z, w ∈ E :=
        nhdsWithin_le_nhds (ho.mem_nhds hzE)
      filter_upwards [hnear] with w hw
      exact ⟨fun hP => (hfalse z hzE hP).elim, fun hP => (hfalse w hw hP).elim⟩
    · have hzU := hi z (mem_singleton_iff.not.mp hz) hzE
      filter_upwards [(hl z hzU).filter_mono nhdsWithin_le_nhds] with w hw
      exact ⟨fun hP => ⟨hw.1, hw.2.trans hP.2⟩, fun hP => ⟨hzU, hw.2.symm.trans hP.2⟩⟩
  obtain ⟨w, hw, hwx⟩ := hn
  have he := hs.induction₂ (fun z w => P z ↔ P w) hlocal
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
    (mem_singleton_iff.not.mpr hne) (mem_singleton_iff.not.mpr hwx)
  exact hfalse w hw (he.mp ⟨hy, rfl⟩)
  -- END PROOF

end LeanLibrary.SectorExterior
