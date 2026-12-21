module

public import LeanLibrary.ComplexDynamics.WindowSlices.Window

/-! WindowSlices — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowSlices








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

structure Sides (g : ℂ → ℝ) (a b c d l r u v H : ℝ) : Prop where
  left : l ∈ Icc a b
  right : r ∈ Icc a b
  bottom : u ∈ Icc c d
  top : v ∈ Icc c d
  vertical : ∀ x, x = l ∨ x = r → (∫ y in Icc c d, g ⟨x,y⟩) ≤ H
  horizontal : ∀ y, y = u ∨ y = v → (∫ x in Icc a b, g ⟨x,y⟩) ≤ H

def inner (a b c d δ : ℝ) := window (a+δ) (b-δ) (c+δ) (d-δ)

theorem inside (hδ : 0 < δ) : inner a b c d δ ⊆ window a b c d := by
  intro z hz
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem.mp hz
  exact mem.mpr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem select (hc : ContinuousOn g (window a b c d)) (hn : ∀ z, 0 ≤ g z)
    (hδ : 0 < δ) (hz : z ∈ inner a b c d δ) :
    ∃ l r u v, Sides g a b c d l r u v (δ⁻¹*(∫ z in window a b c d, g z)) ∧
      inner a b c d δ ⊆ window l r u v := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem.mp hz
  have hp := on_product hc
  have hL : a+δ ≤ b := by linarith
  have hR : a ≤ b-δ := by linarith
  have hU : c+δ ≤ d := by linarith
  have hV : c ≤ d-δ := by linarith
  have hvx (x : ℝ) : 0 ≤ ∫ y in Icc c d, g ⟨x,y⟩ := integral_nonneg (fun _ => hn _)
  have hhy (y : ℝ) : 0 ≤ ∫ x in Icc a b, g ⟨x,y⟩ := integral_nonneg (fun _ => hn _)
  obtain ⟨l,hl,el⟩ := pick hp.integral_prod_left hvx hδ (by ring) le_rfl hL
  obtain ⟨r,hr,er⟩ := pick hp.integral_prod_left hvx hδ (by ring) hR le_rfl
  obtain ⟨u,hu,eu⟩ := pick hp.integral_prod_right hhy hδ (by ring) le_rfl hU
  obtain ⟨v,hv,ev⟩ := pick hp.integral_prod_right hhy hδ (by ring) hV le_rfl
  refine ⟨l,r,u,v,⟨⟨hl.1,hl.2.trans hL⟩,⟨hR.trans hr.1,hr.2⟩,
    ⟨hu.1,hu.2.trans hU⟩,⟨hV.trans hv.1,hv.2⟩,?_,?_⟩,?_⟩
  · intro x hx
    rw [window,integral_verticalRegion continuousOn_const continuousOn_const
      (hc.integrableOn_compact (compact ..))]
    rcases hx with rfl|rfl
    · exact el
    · exact er
  · intro y hy
    rw [horizontal hc]
    rcases hy with rfl|rfl
    · exact eu
    · exact ev
  · intro w hw
    obtain ⟨ha,hb⟩ := mem.mp hw
    exact mem.mpr ⟨Icc_subset_Icc hl.2 hr.1 ha,Icc_subset_Icc hu.2 hv.1 hb⟩

end LeanLibrary.WindowSlices
