module

public import LeanLibrary.ComplexDynamics.Tuning.LocalDegree
public import LeanLibrary.ComplexDynamics.Tuning.CopyBoundary

/-! A criterion for uniqueness of boundary lifts involving only
the local index of the extension in the escape locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.CriticalCoordinate
open Variation LocalDegree
variable {α β : ℝ} {w c d a : ℂ} {m : ℕ} {S U : Set ℂ} {σ : ℂ → ℂ}

/-- The extra requirement on the local extension is entirely outside
the marked locus. There is no index assumption at any boundary point. -/
def PositiveExterior (α β : ℝ) (m : ℕ) (w c : ℂ) : Prop :=
  ∃ (S : Set ℂ) (σ : ℂ → ℂ), S ∈ 𝓝 c ∧ ContinuousOn σ S ∧
    (∀ t ∈ S, σ t ∈ mandelbrotSet ↔ t ∈ returnLocus α β m w) ∧
    (∀ t ∈ S, t ∈ returnLocus α β m w → StraightensTo α β m w t (σ t)) ∧
    ∀ z ∈ S, z ∉ returnLocus α β m w → Positive (fun t => σ t - σ z) z

theorem StraightensTo.local_lifts (h : StraightensTo α β m w c d)
    (hw : WakeData α β m w) (hc : c ∈ frontier mandelbrotSet)
    (hp : PositiveExterior α β m w c) (hu : U ∈ 𝓝 c) :
    ∀ᶠ y in 𝓝 d, y ∈ mandelbrotSet → ∃ t ∈ U, StraightensTo α β m w t y := by
  obtain ⟨S,σ,hs,hσ,ht,he,hp⟩ := hp
  have eq := (he _ (mem_of_mem_nhds hs) (h.source hw)).unique hw h
  have hi : ∀ᶠ z in 𝓝[≠] c, σ z ≠ σ c := by
    filter_upwards [avoids_finite (finite_straightening_fiber hw d) c,
      mem_nhdsWithin_of_mem_nhds hs] with z hn hz
    intro hy
    have hm : σ z ∈ mandelbrotSet := by rw [hy,eq]; exact h.target hw
    exact hn (show StraightensTo α β m w z d from (hy.trans eq) ▸
      he _ hz ((ht _ hz).mp hm))
  have ha : ∃ᶠ z in 𝓝 c, σ z ∉ mandelbrotSet := by
    by_contra hn
    apply hc.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs,not_frequently.mp hn] with z hz hm
    exact ((return_locus_compact hw).2.1 ((ht _ hz).mp (not_not.mp hm))).1
  have hh := LocalDegree.neighborhood (E:=mandelbrotSetᶜ) hs hσ hi ha
    (fun z hz hm => hp z hz (fun h => hm ((ht z hz).mpr h))) (inter_mem hu hs)
  rw [eq] at hh
  filter_upwards [hh] with y hy hm
  obtain ⟨z,⟨hz,hz'⟩,rfl⟩ := hy
  exact ⟨z,hz,he z hz' ((ht z hz').mp hm)⟩

/-- Two boundary sources cannot straighten to the same target if
their exterior extensions both have positive index near the sources. -/
theorem boundary_separation (hw : WakeData α β m w)
    (hc : c ∈ frontier mandelbrotSet) (ha : a ∈ frontier mandelbrotSet)
    (h : StraightensTo α β m w c d) (h' : StraightensTo α β m w a d)
    (hp : c ≠ w → PositiveExterior α β m w c) (hp' : a ≠ w → PositiveExterior α β m w a) :
    c = a := by
  by_cases hd : d = 1/4
  · exact (h.cusp.mp hd).trans (h'.cusp.mp hd).symm
  by_contra hn
  obtain ⟨U,V,hu,hv,hu',hv',hdis⟩ := t2_separation hn
  have h₁ := h.local_lifts hw hc (hp (mt h.cusp.mpr hd)) (hu.mem_nhds hu')
  have h₂ := h'.local_lifts hw ha (hp' (mt h'.cusp.mpr hd)) (hv.mem_nhds hv')
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := mem_closure_iff_nhds.mp
    (frontier_component_limit (h.frontier_target hw hc)) _ (h₁.and h₂)
  have he := union_unique hw hu
  have hm := he.exists.choose_spec.target hw
  obtain ⟨z,hz,hz'⟩ := hb hm
  obtain ⟨y,hy,hy'⟩ := hb' hm
  exact disjoint_left.mp hdis hz ((he.unique hy' hz') ▸ hy)

theorem boundary_unique_of_positive_exterior (hw : WakeData α β m w)
    (hp : ∀ c ∈ frontier (returnLocus α β m w), c ≠ w → PositiveExterior α β m w c)
    (hd : d ∈ frontier mandelbrotSet) :
    ∃! c, c ∈ frontier mandelbrotSet ∧ StraightensTo α β m w c d := by
  rw [← frontier_image hw] at hd
  obtain ⟨c,hc,he⟩ := hd
  have hc' := hc
  rw [return_frontier hw] at hc'
  refine ⟨c,⟨hc'.2,he⟩,?_⟩
  rintro a ⟨ha,h⟩
  exact boundary_separation hw ha hc'.2 h he
    (hp a (by rw [return_frontier hw]; exact ⟨h.source hw,ha⟩)) (hp c hc)

end LeanLibrary.Tuning
