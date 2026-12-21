module

public import LeanLibrary.ComplexDynamics.EscapePaths.Cluster

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {γ : ℝ → ℂ} {b : ℝ} {x : ℕ → ℂ} {l : Filter ℝ}

/-- A connected set of parameters, with a distinguished parameter u at
which the full orbit is close to the chosen cluster orbit. -/
structure Tube (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (x : ℕ → ℂ)
    (r : ℝ) (S : Set ℂ) (u : ℂ) : Prop where
  conn : IsConnected S
  base : u ∈ S
  active : ∀ v ∈ S, Active F D k v
  param : S ⊆ ball (x 0) r
  last : MapsTo (mark F k) S (ball (x k) r)
  close : ∀ i ≤ k, dist (mark F i u) (x i) < r

theorem Tube.mono (t : Tube F D k x r S u) (h : r ≤ R) : Tube F D k x R S u :=
  ⟨t.conn,t.base,t.active,t.param.trans (ball_subset_ball h),
   fun _ hv => ball_subset_ball h (t.last hv),fun i hi => (t.close i hi).trans_le h⟩

theorem Tube.image (t : Tube F D k x r S u) (s : Sheet F D) (hi : i < k) :
    IsConnected (mark F i '' S) ∧ mark F i '' S ⊆ D :=
  ⟨t.conn.image _ (fun _ hv => (s.analytic (t.active _ hv) hi.le).continuousAt.continuousWithinAt),
    image_subset_iff.mpr fun _ hv => t.active _ hv i hi⟩

def Stays (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (x : ℕ → ℂ) (i : ℕ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ S u, Tube F D k x r S u → MapsTo (mark F i) S (ball (x i) ε)

theorem Stays.ratio (ht : Stays F D k x (i+1)) (h0 : x 0 ≠ 0) (he : 0 < ε) :
    ∃ r > 0, ∀ S u, Tube F D k x r S u →
      MapsTo F (mark F i '' S) (ball (x (i+1) / x 0) ε) := by
  have ha : ContinuousAt (fun q : ℂ × ℂ => q.1 / q.2) (x (i+1),x 0) :=
    continuousAt_fst.div continuousAt_snd h0
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ha ε he
  obtain ⟨r,hr,hb⟩ := ht δ hδ
  refine ⟨min r (min δ ‖x 0‖),lt_min hr (lt_min hδ (norm_pos_iff.mpr h0)),?_⟩
  intro S u t z hz
  obtain ⟨v,hv,rfl⟩ := hz
  have hh := lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp (t.param hv))).2
  have hn : v ≠ 0 := by
    intro he
    have := hh.2
    rw [he,dist_zero_left] at this
    exact lt_irrefl _ this
  have h := hd (x := (mark F (i+1) v,v)) (by
    rw [Prod.dist_eq]
    exact max_lt (hb S u (t.mono (min_le_left _ _)) hv) hh.1)
  change dist (mark F (i+1) v/v) (x (i+1)/x 0) < ε at h
  rw [advance,mul_div_cancel_left₀ _ hn] at h
  exact h

variable [l.NeBot]

theorem Cluster.stays (a : Cluster F k γ b l x) (h : Flight F D k γ b p)
    (s : Sheet F D) (d : DisksAt F D 1) (hi : i ≤ k) : Stays F D k x i := by
  induction hi using Nat.decreasingInduction with
  | self => exact fun ε he => ⟨ε,he,fun _ _ t => t.last⟩
  | of_succ i hi ih =>
    intro ε he
    have hn := a.nz h s (Nat.zero_le k)
    obtain ⟨δ,hδ,hh⟩ := s.small d (div_ne_zero (a.nz h s hi) hn) (half_pos he) h.outside
    obtain ⟨r,hr,hb⟩ := ih.ratio hn hδ
    refine ⟨min r (ε/2),lt_min hr (half_pos he),?_⟩
    intro S u t v hv
    have H := t.mono (min_le_left _ _)
    obtain ⟨hc,hs⟩ := t.image s hi
    have hu := hh _ hc hs (hb S u H) _ (mem_image_of_mem _ t.base) _ (mem_image_of_mem _ hv)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu
      ((t.close i hi.le).trans_le (min_le_right _ _))).trans_eq (add_halves ε))

/-- If the limiting mark is on the boundary, the radius of the parameter
disk can be fixed independently of the required accuracy at that mark. -/
theorem Cluster.collapse (a : Cluster F k γ b l x) (h : Flight F D k γ b p)
    (s : Sheet F D) (d : DisksAt F D 1) (hi : i < k) (hx : x i ∉ D) :
    ∃ r > 0, ∀ S u, Tube F D k x r S u →
      ∀ v ∈ S, dist (mark F i v) (x i) ≤ 2 * dist (mark F i u) (x i) := by
  have hn := a.nz h s (Nat.zero_le k)
  obtain ⟨δ,hδ,hh⟩ := (s.disks d (div_ne_zero (a.nz h s hi) hn)).control zero_lt_one
  obtain ⟨r,hr,hb⟩ := (a.stays h s d hi).ratio hn hδ
  refine ⟨r,hr,?_⟩
  intro S u t v hv
  obtain ⟨hc,hs⟩ := t.image s hi
  have hu := (hh _ hc hs (hb S u t)).2 _ (mem_image_of_mem _ t.base) _ (mem_image_of_mem _ hv) _ hx
  exact (dist_triangle _ _ _).trans (by linarith)

end LeanLibrary.EscapePaths
