module

public import LeanLibrary.ComplexDynamics.PrepetalCollar.Rim

/-! PrepetalCollar — Glue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCollar
open LeanLibrary.SelectedInverse LeanLibrary.CriticalChartBox LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

variable {R P : ℝ}

def join (R : ℝ) (u v : ℂ → ℂ) (z : ℂ) := if scale z ≤ R+1 then u z else v z
def endSet (R P : ℝ) := band P ∩ side R

theorem on_overlap (h : 2 ≤ R) (hu : AnalyticOnNhd ℂ u (rim R)) (hv : AnalyticOnNhd ℂ v (rim R))
    (he : u =ᶠ[𝓝 (pin R)] v) (hz : z ∈ rim R) : u =ᶠ[𝓝 z] v := by
  have hc := rim_connected h
  have hi := hu.eqOn_of_preconnected_of_eventuallyEq hv hc (mem_of_mem_nhds (pin_in h)) he
  have ha := hc.preperfect_of_nontrivial (big h) _ hz
  exact ((hu z hz).frequently_eq_iff_eventually_eq (hv z hz)).mp
    ((accPt_iff_frequently_nhdsNE.mp ha).mono fun _ ht => hi ht)

theorem glue (h : 2 ≤ R) (hp : R+2 ≤ P)
    (hu : AnalyticOnNhd ℂ u (core R)) (hv : AnalyticOnNhd ℂ v (endSet R P))
    (he : u =ᶠ[𝓝 (pin R)] v) :
    (∀ z ∈ core R, join R u v =ᶠ[𝓝 z] u) ∧
    (∀ z ∈ endSet R P, join R u v =ᶠ[𝓝 z] v) := by
  have hi : rim R ⊆ endSet R P := fun _ hz => ⟨box_band hp hz.1,hz.2⟩
  have hc (z : ℂ) (hz : z ∈ rim R) : join R u v =ᶠ[𝓝 z] u ∧ join R u v =ᶠ[𝓝 z] v := by
    have hh := on_overlap h (hu.mono inter_subset_left) (hv.mono hi) he hz
    have hl : join R u v =ᶠ[𝓝 z] u := by
      filter_upwards [hh] with t ht
      simp only [join,ht,ite_self]
    exact ⟨hl,hl.trans hh⟩
  constructor
  · intro z hz
    by_cases hs : R ≤ scale z
    · exact (hc z ⟨hz,hs⟩).1
    filter_upwards [scale_cont.continuousAt.eventually
      (gt_mem_nhds (show scale z < R+1 by linarith))] with t ht
    exact ite_eq_left (le_of_lt ht)
  intro z hz
  by_cases hs : scale z ≤ R+2
  · exact (hc z ⟨core_iff.mpr ⟨hz.1.1,hs⟩,hz.2⟩).2
  filter_upwards [scale_cont.continuousAt.eventually
    (lt_mem_nhds (show R+1 < scale z by linarith))] with t ht
  exact ite_eq_right (not_le_of_gt ht)

/-- Exactly one comparison of limits on the overlap is needed. -/
theorem one_mark (h : 2 ≤ R)
    (hf : Moves F f x) (hd : deriv f x ≠ 0)
    (hx : Tendsto (fun i => X i (pin R)) atTop (𝓝 x))
    (hy : Tendsto (fun i => Y i (pin R)) atTop (𝓝 x))
    (ha : ∀ᶠ i in atTop, ContinuousAt (X i) (pin R) ∧ ContinuousAt (Y i) (pin R) ∧
      EqOn (F i ∘ X i) (F i ∘ Y i) (rim R)) :
    ∀ᶠ i in atTop, X i =ᶠ[𝓝 (pin R)] Y i := by
  obtain ⟨r,hr,hi⟩ := hf.local_inj hd
  filter_upwards [ha,hi,hx.eventually (ball_mem_nhds _ hr),hy.eventually
    (ball_mem_nhds _ hr)] with i hi' hin hab hbb
  filter_upwards [hi'.1.eventually (isOpen_ball.mem_nhds hab),
    hi'.2.1.eventually (isOpen_ball.mem_nhds hbb),pin_in h] with z h₁ h₂ hz
  exact hin h₁ h₂ (hi'.2.2 hz)

end LeanLibrary.PrepetalCollar
