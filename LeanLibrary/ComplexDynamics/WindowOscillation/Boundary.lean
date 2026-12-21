module

public import LeanLibrary.ComplexDynamics.WindowOscillation.Line

/-! WindowOscillation — Boundary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowOscillation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

def border (l r u v : ℝ) (z : ℂ) : Prop :=
  (z.re = l ∨ z.re = r) ∨ (z.im = u ∨ z.im = v)

theorem sub (h : Sides g a b c d l r u v M) : window l r u v ⊆ window a b c d := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem.mp hz
  exact mem.mpr ⟨Icc_subset_Icc h.left.1 h.right.2 hx,Icc_subset_Icc h.bottom.1 h.top.2 hy⟩

theorem on_edge (h : Sides g a b c d l r u v M) (hc : Controlled F g a b c d)
    (hz : z ∈ window l r u v) (he : border l r u v z) :
    dist (F z) (F ⟨l,u⟩) ≤ 2*M := by
  obtain ⟨hx,hy⟩ := mem.mp (sub h hz)
  rcases he with hx'|hy'
  · refine (dist_triangle _ (F ⟨z.re,u⟩) _).trans ?_
    have ha := (hc.vert _ hx _ hy _ h.bottom).trans (h.vertical _ hx')
    have hb := (hc.horiz _ h.bottom _ hx _ h.left).trans (h.horizontal _ (.inl rfl))
    rw [two_mul]
    exact add_le_add ha hb
  · refine (dist_triangle _ (F ⟨l,z.im⟩) _).trans ?_
    have ha := (hc.horiz _ hy _ hx _ h.left).trans (h.horizontal _ hy')
    have hb := (hc.vert _ h.left _ hy _ h.bottom).trans (h.vertical _ (.inl rfl))
    rw [two_mul]
    exact add_le_add ha hb

def OpenAt (H : ℂ → ℂ) (z : ℂ) := ∀ U ∈ 𝓝 z, H '' U ∈ 𝓝 (H z)

theorem maximum (h : ContinuousOn H (window l r u v))
    (ho : ∀ z ∈ window l r u v, OpenAt H z) (hz : z ∈ window l r u v)
    (q : ℂ) (hh : ∀ w ∈ window l r u v, border l r u v w → dist (H w) q ≤ M) :
    dist (H z) q ≤ M := by
  obtain ⟨w,hw,hm⟩ := (compact l r u v).exists_isMaxOn ⟨z,hz⟩
    (show ContinuousOn (fun x => dist (H x) q) _ from fun t ht =>
      (h t ht).dist continuousWithinAt_const)
  refine (show dist (H z) q ≤ dist (H w) q from hm hz).trans (hh w hw ?_)
  by_contra hb
  unfold border at hb
  push Not at hb
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem.mp hw
  have ht : window l r u v ∈ 𝓝 w := by
    have ha := continuous_re.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (lt_of_le_of_ne h₁ hb.1.1.symm) (lt_of_le_of_ne h₂ hb.1.2))
    have hc := continuous_im.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (lt_of_le_of_ne h₃ hb.2.1.symm) (lt_of_le_of_ne h₄ hb.2.2))
    exact mem_of_superset (inter_mem ha hc) (fun _ hx => mem.mpr hx)
  have he : H w ∈ interior (closedBall q (dist (H w) q)) := by
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho w hw _ ht) ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact mem_closedBall.mpr (hm hy)
  rw [interior_closedBall',mem_ball] at he
  exact lt_irrefl _ he

end LeanLibrary.WindowOscillation
