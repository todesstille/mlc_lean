module

public import LeanLibrary.ComplexDynamics.AngularLog.Defs

public section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

theorem ratio_tube {D : Angle × unitInterval → ℂ} (h : Continuous D)
    {u : Angle} (hn : ∀ t, D (u,t) ≠ 0) :
    ∀ᶠ v in 𝓝 u, ∀ t, 0 < (D (v,t) / D (u,t)).re := by
  -- BEGIN PROOF
  let S : Set (Angle × unitInterval) := {w | 0 < (D w / D (u, w.2)).re}
  have hc : Continuous (fun w : Angle × unitInterval => D (u, w.2)) :=
    h.comp (continuous_const.prodMk continuous_snd)
  have ho : IsOpen S :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (h.div hc (fun w => hn w.2)))
  have hs : ({u} : Set Angle) ×ˢ (univ : Set unitInterval) ⊆ S := by
    rintro ⟨v, t⟩ ⟨hv, _⟩
    have hv' : v = u := mem_singleton_iff.mp hv
    subst v
    change 0 < (D (u, t) / D (u, t)).re
    rw [div_self (hn t), Complex.one_re]
    exact zero_lt_one
  obtain ⟨V, W, hV, _, hu, hW, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  filter_upwards [hV.mem_nhds (hu (mem_singleton u))] with v hv t
  exact hvw (show (v, t) ∈ V ×ˢ W from ⟨hv, hW (mem_univ t)⟩)
  -- END PROOF

end LeanLibrary.AngularLog
