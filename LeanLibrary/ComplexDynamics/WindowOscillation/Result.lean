module

public import LeanLibrary.ComplexDynamics.WindowOscillation.Boundary

/-! WindowOscillation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowOscillation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

theorem compare (hh : ContinuousOn H (window a b c d))
    (ho : ∀ z ∈ window a b c d, OpenAt H z)
    (hc : Controlled F g a b c d) (hδ : 0 < δ)
    (hz : z ∈ inner a b c d δ) (hw : w ∈ inner a b c d δ)
    {ε : ℝ} (he : ∀ x ∈ window a b c d, dist (H x) (F x) < ε) :
    dist (H z) (H w) ≤ 2*ε + 4*(δ⁻¹*(∫ z in window a b c d, g z)) := by
  obtain ⟨l,r,u,v,hs,hsub⟩ := select hc.continuous hc.nonneg hδ hz
  have ha (x) (hx : x ∈ window l r u v) :
      dist (H x) (F ⟨l,u⟩) ≤ ε + 2*(δ⁻¹*(∫ z in window a b c d, g z)) := by
    refine maximum (hh.mono (sub hs)) (fun y hy => ho _ (sub hs hy)) hx _ ?_
    intro y hy hb
    exact (dist_triangle _ (F y) _).trans (add_le_add (he y (sub hs hy)).le (on_edge hs hc hy hb))
  exact (dist_triangle_right _ _ (F ⟨l,u⟩)).trans
    ((add_le_add (ha _ (hsub hz)) (ha _ (hsub hw))).trans_eq (by ring))

theorem limit {F : ℕ → ℂ → ℂ} {g : ℕ → ℂ → ℝ}
    (hh : ContinuousOn H (window a b c d)) (ho : ∀ z ∈ window a b c d, OpenAt H z)
    (hc : ∀ n, Controlled (F n) (g n) a b c d)
    (ht : TendstoUniformlyOn F H atTop (window a b c d))
    (hi : Tendsto (fun n => ∫ z in window a b c d, g n z) atTop (𝓝 M))
    (hδ : 0 < δ) (hz : z ∈ inner a b c d δ) (hw : w ∈ inner a b c d δ) :
    dist (H z) (H w) ≤ 4*(δ⁻¹*M) := by
  have he : Tendsto (fun ε : ℝ => 2*ε + 4*(δ⁻¹*M)) (𝓝[>] 0) (𝓝 (4*(δ⁻¹*M))) := by
    have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht'.const_mul 2).add_const (4*(δ⁻¹*M))
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply ge_of_tendsto (((hi.const_mul δ⁻¹).const_mul 4).const_add (2*ε))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
  exact compare hh ho (hc n) hδ hz hw hn

end LeanLibrary.WindowOscillation
