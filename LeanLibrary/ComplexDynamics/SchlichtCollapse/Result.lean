module

public import LeanLibrary.ComplexDynamics.SchlichtCollapse.Disks

/-! SchlichtCollapse — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtCollapse

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

theorem propagate (ho : IsOpen U) (hc : IsPreconnected U)
    (h : Branches U F) (hx : x ∈ U) (hm : Flat F u x) :
    ∀ z ∈ U, Flat F u z := by
  let W := {w | w ∈ U ∧ Flat F u w}
  have hw : IsOpen W := by
    refine Metric.isOpen_iff.mpr fun w h₁ => ?_
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho w h₁.1
    exact ⟨r/2,half_pos hr,fun z hz =>
      ⟨hs (ball_subset_ball (half_le_self hr.le) hz),
        h₁.2.move (h.disk hr hs) (mem_ball.mp hz)⟩⟩
  have he : closure W ∩ U ⊆ W := by
    rintro z ⟨hz,hu⟩
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hu
    obtain ⟨w,hh,hd⟩ := Metric.mem_closure_iff.mp hz (r/2/2) (by positivity)
    have ht : ball w (r/2) ⊆ U := by
      intro y hy
      exact hs (mem_ball.mpr (by linarith [dist_triangle_right y z w,mem_ball.mp hy]))
    exact ⟨hu,hh.2.move (h.disk (half_pos hr) ht) hd⟩
  exact fun z hz => (hc.subset_of_closure_inter_subset hw ⟨x,hx,hx,hm⟩ he hz).2

/-- Uniform entry in every neighborhood of the limit on each compact
subset. The eventual threshold may depend on the compact and the sheet. -/
theorem compact_entry (ho : IsOpen U) (hc : IsPreconnected U) (h : Branches U F)
    (hx : x ∈ U) (hm : Flat F u x) {K W : Set ℂ} (hk : IsCompact K) (hs : K ⊆ U)
    (hw : W ∈ 𝓝 u) :
    ∀ᶠ n in atTop, MapsTo (F n) K W := by
  obtain ⟨ε,he,ht⟩ := Metric.mem_nhds_iff.mp hw
  have hi (z : K) : ∃ r > (0:ℝ), ∀ᶠ n in atTop, MapsTo (F n) (ball z.val r) W := by
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho z.val (hs z.property)
    refine ⟨r/2,half_pos hr,?_⟩
    have hg := propagate ho hc h hx hm _ (hs z.property)
    exact (hg.small (h.disk hr hr') he).mono fun _ hn _ hz => ht (hn _ hz).1
  choose r hr hh using hi
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun z => isOpen_ball) (fun z hz =>
      mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  filter_upwards [(s.eventually_all.mpr fun z _ => hh z)] with n hn z hz
  obtain ⟨v,hv,hz'⟩ := mem_iUnion₂.mp (hsub hz)
  exact hn v hv hz'

end LeanLibrary.SchlichtCollapse
