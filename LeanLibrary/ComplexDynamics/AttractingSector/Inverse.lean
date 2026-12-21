module

public import LeanLibrary.ComplexDynamics.AttractingSector.Range

/-! Enlarging the sector at the vertex for a holomorphic inverse on the closed half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- Local univalence at the corner and the global lower chord bound
permit adjoining a disk without introducing another preimage. -/
theorem enlarge (hg : Tilted f g) : ∃ U : Set ℂ, sector ⊆ U ∧ InjOn g U ∧
    ∀ z ∈ sector, g z ∈ target → U ∈ 𝓝 z := by
  have hm : (27:ℂ) ∈ sector := Or.inl (vertex _)
  have ha := sector_coord hg 27 hm
  obtain ⟨V,hV,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mpr (regular hg hm)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  let W := V ∩ g ⁻¹' ball (g 27) (0.022*r)
  have hW : W ∈ 𝓝 (27:ℂ) :=
    inter_mem hV (ha.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
  have hs {z w : ℂ} (hz : z ∈ sector) (hw : w ∈ W) (he : g z = g w) : z = w := by
    have hh := hw.2
    rw [mem_preimage,mem_ball,dist_eq_norm,← he] at hh
    have hn := (sector_length hg hz hm).1.trans_lt hh
    have hx : z ∈ V := hb (by rw [mem_ball,dist_eq_norm];linarith)
    exact hi hx hw.1 he
  refine ⟨sector ∪ W,subset_union_left,?_,?_⟩
  · intro z hz w hw he
    rcases hz with h|h <;> rcases hw with k|k
    · exact sector_inj hg h k he
    · exact hs h k he
    · exact (hs k h he.symm).symm
    · exact hi h.1 k.1 he
  · intro z hz hw
    by_cases hn : z ∈ interior sector
    · exact mem_of_superset (mem_interior_iff_mem_nhds.mp hn) subset_union_left
    · rw [boundary_vertex hg hz hn hw]
      exact mem_of_superset hW subset_union_right

structure Inverse (g j : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ j target
  maps : MapsTo j target sector
  right : RightInvOn j g target
  derivative : ∀ w ∈ target, deriv j w * deriv g (j w) = 1

theorem inverse_exists (hf : f ∈ baseClass) (hg : Tilted f g) : ∃ j, Inverse g j := by
  obtain ⟨U,hu,hi,hb⟩ := enlarge hg
  let j := invFunOn g U
  have hm : ∀ w ∈ target, j w ∈ sector ∧ g (j w) = w := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := target_surj hf hg hw
    rw [show j (g z) = z from hi.leftInvOn_invFunOn (hu hz)]
    exact ⟨hz,rfl⟩
  have ha (w : ℂ) (hw : w ∈ target) : AnalyticAt ℂ j w ∧ deriv j w * deriv g (j w) = 1 := by
    obtain ⟨hz,he⟩ := hm w hw
    have hh := hb _ hz (he.symm ▸ hw)
    have h₀ : j ∘ g =ᶠ[𝓝 (j w)] id := (eventually_mem_set.mpr hh).mono
      (fun z hz => hi.leftInvOn_invFunOn hz)
    have h₁ := sector_coord hg _ hz
    have hj : AnalyticAt ℂ j (g (j w)) :=
      (analyticAt_comp_iff_of_deriv_ne_zero h₁ (regular hg hz)).mp (analyticAt_id.congr h₀.symm)
    have hx := h₀.deriv_eq
    rw [deriv_comp _ hj.differentiableAt h₁.differentiableAt,he,deriv_id] at hx
    rw [he] at hj
    exact ⟨hj,hx⟩
  exact ⟨j,fun w hw => (ha w hw).1,fun _ hw => (hm _ hw).1,fun _ hw => (hm _ hw).2,
    fun w hw => (ha w hw).2⟩

end LeanLibrary.AttractingSector
