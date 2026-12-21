module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstReturn

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

/-- Uniform smallness on the entire lifted segment, from smallness at
one point. The target neighbourhood is chosen *before* the tolerances.
It also works for paths through the exceptional value p / v = 1. -/
theorem Exit.retain (h : Exit F D k v) (s : Sheet F D) (d : DisksAt F D 1) (hp : p ≠ 0) :
    ∃ δ > 0, ∀ ε > 0, ∃ η > 0, ∀ S : Set ℂ, IsPathConnected S →
      (∀ w ∈ S, Active F D (k+1) w) → MapsTo (mark F (k+1)) S (ball p δ) →
      ∀ u ∈ S, dist u v < η → S ⊆ ball v ε := by
  obtain ⟨R,hR,hs⟩ := h.separation s
  have hn := h.param s
  obtain ⟨b,hb,hc⟩ := (s.disks d (div_ne_zero hp hn)).control zero_lt_one
  have ha : ContinuousAt (fun z : ℂ × ℂ => z.1 / z.2) (p,v) :=
    continuousAt_fst.div continuousAt_snd hn
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ha b hb
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  let r := min R (min ε (min (δ/2) (‖v‖/2)))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨h1,h2⟩ := le_min_iff.mp (show r ≤ min R _ from le_rfl)
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  obtain ⟨h5,h6⟩ := le_min_iff.mp h4
  obtain ⟨m,hm,hsep⟩ := hs r hr h1
  obtain ⟨a,ha,hh⟩ := Metric.continuousAt_iff.mp
    (s.analytic h.before le_rfl).continuousAt (m/2) (half_pos hm)
  refine ⟨min r a,lt_min hr ha,?_⟩
  intro S hS hA hF u hu hub
  obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hub
  suffices S ⊆ ball v r from this.trans (ball_subset_ball h3)
  by_contra ht
  obtain ⟨T,ht,hT,hU,hB,x,hx,he⟩ := sphere_contact (mem_ball.mpr hu1) hS hu ht
  have hmT : IsConnected (mark F k '' T) := hT.image _ (fun w hw =>
    (s.analytic (hA _ (ht hw)) (Nat.le_succ k)).continuousAt.continuousWithinAt)
  have hD : mark F k '' T ⊆ D :=
    image_subset_iff.mpr fun w hw => hA _ (ht hw) k (Nat.lt_succ_self _)
  have hq : MapsTo F (mark F k '' T) (ball (p/v) b) := by
    rintro _ ⟨w,hw,rfl⟩
    have H := mem_closedBall.mp (hB hw)
    have hw0 : w ≠ 0 := by
      intro hw0
      rw [hw0,dist_zero_left] at H
      linarith [norm_pos_iff.mpr hn]
    have H' := hd (x := (mark F (k+1) w,w))
      (show dist (mark F (k+1) w,w) (p,v) < δ by
        rw [Prod.dist_eq]; exact max_lt (hF (ht hw)) (by linarith))
    change dist (mark F (k+1) w / w) (p/v) < b at H'
    rwa [advance,mul_div_cancel_left₀ _ hw0] at H'
  have H := (hc _ hmT hD hq).2 _ (mem_image_of_mem _ hU) _
    (mem_image_of_mem _ hx) _ h.exit
  linarith [dist_triangle (mark F k x) (mark F k u) (mark F k v), hsep x he, hh hu2]

end LeanLibrary.EscapePaths
