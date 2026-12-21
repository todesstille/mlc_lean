module

public import LeanLibrary.ComplexDynamics.ProperInverseDisk.Sheets

/-! ProperInverseDisk — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProperInverseDisk

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

/-- The closures need not have a common bound, or stay a uniform distance
from the boundary of the domain. The disk radius is common to the fiber. -/
theorem evenly (hd : IsOpen D) (hc : Convex ℝ D) (hx : x ∈ D)
    (hl : IsLocalHomeomorphOn F (F ⁻¹' D))
    (hk : ∀ t ∈ F ⁻¹' D, IsCompact (closure (connectedComponentIn (F ⁻¹' D) t)) ∧
      ContinuousOn F (closure (connectedComponentIn (F ⁻¹' D) t))) :
    IsEvenlyCovered F x (F ⁻¹' {x}) := by
  apply sheets hd hx hl
  have ho : IsOpen (F ⁻¹' D) := isOpen_iff_mem_nhds.mpr fun _ h =>
    (hl.continuousAt h).preimage_mem_nhds (hd.mem_nhds h)
  intro t ht
  exact bijection ho.connectedComponentIn
    ⟨⟨t,mem_connectedComponentIn ht⟩,isPreconnected_connectedComponentIn⟩ hd hc
    (fun _ hz => connectedComponentIn_subset (F ⁻¹' D) t hz)
    (HornContinuation.closure_component ht) (hk t ht).1 (hk t ht).2
    (hl.mono (connectedComponentIn_subset _ _))

/-- A criterion for a partial holomorphic function extended by arbitrary
values outside its domain which avoid the base. -/
theorem covering (hd : IsOpen D) (hf : AnalyticOnNhd ℂ F U)
    (hs : F ⁻¹' D ⊆ U) (hn : ∀ z ∈ F ⁻¹' D, deriv F z ≠ 0)
    (hk : ∀ x ∈ D, ∃ r > 0, ∀ S : Set ℂ, IsPreconnected S → S ⊆ U →
      MapsTo F S (ball x r) → IsCompact (closure S) ∧ closure S ⊆ U) :
    IsCoveringMapOn F D := by
  intro x hx
  obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp hd x hx
  obtain ⟨r,hr,hr'⟩ := hk _ hx
  have he : ball x (min b r) ⊆ D := (ball_subset_ball (min_le_left b r)).trans hb'
  refine evenly isOpen_ball (convex_ball x _) (mem_ball_self (lt_min hb hr))
    ((local_chart (hf.mono hs) hn).mono (preimage_mono he)) ?_
  intro t _
  have hu := (connectedComponentIn_subset (F ⁻¹' ball x (min b r)) t)
  have hh := hr' _ isPreconnected_connectedComponentIn (hu.trans ((preimage_mono he).trans hs))
    (fun _ hz => ball_subset_ball (min_le_right b r) (hu hz))
  exact ⟨hh.1,hf.continuousOn.mono hh.2⟩

end LeanLibrary.ProperInverseDisk
