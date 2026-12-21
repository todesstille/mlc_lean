module

public import LeanLibrary.ComplexDynamics.EscapePaths.Shrink

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

/-- Local inverse disks above y. For simple ramification the lifting
coordinate is a square root. No global branch labeling is assumed. -/
def DisksAt (F : ℂ → ℂ) (D : Set ℂ) (y : ℂ) : Prop :=
  ∃ R > 0, ∃ δ > 0, ∀ x ∈ D, F x ∈ ball y δ →
    ∃ g : ℂ → ℂ, Disk g 0 R ∧ MapsTo g (ball 0 R) D ∧ x ∈ g '' ball 0 R ∧
      ∀ u ∈ ball (0:ℂ) R, dist (F (g u)) y = ‖u‖ ∨ dist (F (g u)) y = ‖u‖^2

theorem Sheet.regular_disks (s : Sheet F D) (hy : y ∈ regular_values) :
    DisksAt F D y := by
  obtain ⟨R,hR,hB⟩ := Metric.isOpen_iff.mp values_open y hy
  refine ⟨R,hR,R,hR,?_⟩
  intro x hx hFX
  let G (u : ℂ) := y + u
  have hm : MapsTo G (ball 0 R) regular_values := by
    intro u hu
    apply hB
    simpa [G,mem_ball,dist_eq_norm] using hu
  have hu : F x - y ∈ ball (0:ℂ) R := by simpa [mem_ball,dist_eq_norm] using hFX
  have he : D.indicator F x = G (F x - y) := by rw [indicator_of_mem hx]; unfold G; ring
  obtain ⟨g,hg,h0,hd,hf⟩ := lift_convex isOpen_ball (convex_ball 0 R)
    s.cover s.cover_analytic (fun _ _ => analyticAt_const.add analyticAt_id) hm hu he
  refine ⟨g,⟨hR,hg,?_⟩,fun _ h => s.on_cover (hd h),⟨_,hu,h0⟩,?_⟩
  · intro u hu w hw h
    have hh := hf u hu
    rw [h,hf _ hw] at hh
    exact (add_left_cancel hh).symm
  · intro u hu
    have hh := hf u hu
    rw [indicator_of_mem (s.on_cover (hd hu))] at hh
    exact Or.inl (by rw [hh]; simp [dist_eq_norm])

theorem disk_open (d : Disk g a R) (hr : r ≤ R) : IsOpen (g '' ball a r) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have h := ball_subset_ball hr hz
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (d.analytic z h)).mp
    ⟨_,isOpen_ball.mem_nhds h,d.injective⟩
  rw [← (d.analytic z h).hasStrictDerivAt.map_nhds_eq hd]
  exact mem_map.mpr (mem_of_superset (isOpen_ball.mem_nhds hz) (subset_preimage_image _ _))

theorem DisksAt.inner (h : DisksAt F D y) (ht : 0 < τ) (ht' : τ < 1) :
    ∃ δ > 0, ∀ S : Set ℂ, IsConnected S → S ⊆ D → MapsTo F S (ball y δ) →
      ∃ (g : ℂ → ℂ) (R : ℝ), Disk g 0 R ∧ MapsTo g (ball 0 R) D ∧
        S ⊆ g '' ball 0 (τ*R) := by
  obtain ⟨R,hR,η,hη,hg⟩ := h
  let r := τ*R
  have hr : 0 < r := mul_pos ht hR
  have hl : r < R := mul_lt_of_lt_one_left hR ht'
  refine ⟨min η (min r (r^2)),by positivity,?_⟩
  intro S hs hd hm
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨g,d,hg,hx',hpow⟩ := hg x (hd hx) (ball_subset_ball (min_le_left _ _) (hm hx))
  refine ⟨g,R,d,hg,?_⟩
  have hh (z : ℂ) (hz : z ∈ S) (h : z ∈ g '' ball 0 R) : z ∈ g '' ball 0 r := by
    obtain ⟨u,hu,rfl⟩ := h
    refine ⟨u,mem_ball_zero_iff.mpr ?_,rfl⟩
    have he := lt_min_iff.mp (mem_ball.mp (hm hz))
    rcases hpow u hu with he'|he'
    · exact he' ▸ (lt_min_iff.mp he.2).1
    · have hq := (lt_min_iff.mp he.2).2
      rw [he'] at hq
      nlinarith
  have H := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn
    (d.analytic.continuousOn.mono (closedBall_subset_ball hl))
  refine hs.isPreconnected.subset_left_of_subset_union (disk_open d hl.le)
    H.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
    ?_ ⟨x,hx,hh x hx hx'⟩
  intro z hz
  by_cases hu : z ∈ g '' closedBall 0 r
  · exact Or.inl (hh z hz (image_mono (closedBall_subset_ball hl) hu))
  · exact Or.inr hu

end LeanLibrary.EscapePaths
