module

public import LeanLibrary.ComplexDynamics.ExteriorWedges.Result

/-! Part I §6. Uniform shrinkage of univalent inverse branches from one marked germ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtCollapse

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

/-- Only the value and derivative at one point are tested. -/
def Flat (F : ℕ → ℂ → ℂ) (u x : ℂ) :=
  Tendsto (fun n => F n x) atTop (𝓝 u) ∧ Tendsto (fun n => ‖deriv (F n) x‖) atTop (𝓝 0)

def Branches (U : Set ℂ) (F : ℕ → ℂ → ℂ) :=
  ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) U ∧ InjOn (F n) U

theorem Branches.disk (h : Branches U F) (hr : 0 < r) (hs : ball x r ⊆ U) :
    ∀ᶠ n in atTop, Disk (F n) x r :=
  h.mono fun _ hn => ⟨hr,fun _ hz => hn.1 _ (hs hz),hn.2.mono hs⟩

theorem Flat.small (hx : Flat F u x) (hd : ∀ᶠ n in atTop, Disk (F n) x r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ ball x (r/2), dist (F n z) u < ε ∧ ‖deriv (F n) z‖ < ε := by
  have ht := ((tendsto_const_nhds (x:=(4:ℝ))).mul hx.2).mul_const (r/2)
  have ht' := (tendsto_const_nhds (x:=(17:ℝ))).mul hx.2
  rw [mul_zero,zero_mul] at ht
  rw [mul_zero] at ht'
  filter_upwards [hd,hx.1.eventually (ball_mem_nhds _ (half_pos he)),
    ht.eventually (gt_mem_nhds (half_pos he)),ht'.eventually (gt_mem_nhds he)]
    with n hn hh ha hb z hz
  have hw := (mem_ball.mp hz).le
  have h₁ := ((hn.radial hw).2.trans (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4 * ‖deriv (F n) x‖))).trans_lt ha
  have h₂ := (div_le_iff₀ hn.center).mp (hn.ratio hw).2.1
  exact ⟨(dist_triangle _ (F n x) u).trans_lt
    ((add_lt_add h₁ (mem_ball.mp hh)).trans_eq (add_halves ε)),h₂.trans_lt hb⟩

theorem Flat.move (hx : Flat F u x) (hd : ∀ᶠ n in atTop, Disk (F n) x r)
    (hy : dist y x < r/2) : Flat F u y := by
  constructor
  · exact Metric.tendsto_nhds.mpr fun _ he => (hx.small hd he).mono fun _ hn => (hn _ hy).1
  · exact Metric.tendsto_nhds.mpr fun _ he => (hx.small hd he).mono fun _ hn => by
      simpa only [Real.dist_eq,sub_zero,abs_norm] using! (hn y hy).2

end LeanLibrary.SchlichtCollapse
