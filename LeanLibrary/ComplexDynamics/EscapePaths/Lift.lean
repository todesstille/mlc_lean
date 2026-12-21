module

public import LeanLibrary.ComplexDynamics.EscapePaths.Maximal

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

def chart (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) :=
  {v | Active F D k v ∧ deriv (mark F k) v ≠ 0}

def project (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (u : chart F D k) := mark F k u.val

theorem Sheet.local_chart (s : Sheet F D) (k : ℕ) :
    IsLocalHomeomorph (project F D k) := by
  have ho : IsOpen (chart F D k) := by
    refine isOpen_iff_mem_nhds.mpr fun v h => ?_
    exact ((s.active_open k).eventually_mem h.1).and
      ((s.analytic h.1 le_rfl).deriv.continuousAt.eventually (eventually_ne_nhds h.2))
  have hl := ProperInverseDisk.local_chart (F := mark F k) (U := chart F D k)
    (fun _ h => s.analytic h.1 le_rfl) (fun _ h => h.2)
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hl.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun z _ => z.property))

local notation "J" => unitInterval

/-- All paths in the closed exterior lift, even those repeatedly touching the boundary. -/
theorem Sheet.path (s : Sheet F D) (d : DisksAt F D 1)
    (f : C(J,ℂ)) (hf : ∀ t, f t ∉ D) (e : chart F D k)
    (he : project F D k e = f 0) :
    ∃ G : C(J,chart F D k), G 0 = e ∧ project F D k ∘ G = f := by
  let p : Path (f 0) (f 1) := ⟨f,rfl,rfl⟩
  have hp (b : ℝ) : p.extend b ∉ D := by
    have hm : p.extend b ∈ range p.extend := mem_range_self b
    rw [p.extend_range] at hm
    obtain ⟨t,h⟩ := hm
    rw [← h]
    exact hf t
  have hc (b : ℝ) (_hb : 0 ≤ b) (g : ℝ → chart F D k)
      (hg : Run (project F D k) p.extend e b g) :
      ∃ w, project F D k w = p.extend b ∧ Tendsto g (𝓝[<] b) (𝓝 w) := by
    have h : Flight F D k (Subtype.val ∘ g) b (p.extend b) := by
      refine ⟨?_,?_,hp b⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨(g t).property.1,continuous_subtype_val.continuousAt.comp
          (hg.cont.continuousAt (isOpen_Iio.mem_nhds ht))⟩
      · exact (p.continuous_extend.continuousWithinAt (x := b) (s := Iio b)).tendsto.congr'
          (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun t ht => (hg.over _ ht).symm)
    obtain ⟨v,hv,ht⟩ := h.endpoint s d
    have hex : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hp b⟩
    exact ⟨⟨v,hv.1,hex.simple s⟩,hv.2,tendsto_subtype_rng.mpr ht⟩
  obtain ⟨g,hg⟩ := maximal_run (s.local_chart k) p.continuous_extend
    (fun _ h => he.trans (p.extend_of_le_zero h.le).symm) hc
  have H (t : J) : (t : ℝ) < 2 := t.property.2.trans_lt (by norm_num)
  refine ⟨⟨fun t => g t, hg.cont.comp_continuous continuous_subtype_val H⟩,?_,?_⟩
  · have hlim : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) :=
      (hg.cont.continuousAt (isOpen_Iio.mem_nhds (show (0:ℝ) < 2 by norm_num))).continuousWithinAt
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hg.start t (lt_trans ht (by norm_num)) ht).symm
  · exact funext fun t => (hg.over _ (H t)).trans (p.extend_extends' t)

end LeanLibrary.EscapePaths
