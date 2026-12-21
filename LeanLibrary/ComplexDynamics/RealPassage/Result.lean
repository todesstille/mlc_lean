module

public import LeanLibrary.ComplexDynamics.RealPassage.Entry

/-! RealPassage — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

variable {m : ℕ} {l l' : Filter ℕ}

theorem limiting_passage [NeBot l] (hl : l ≤ atTop)
    (hy : Tendsto (fun n => flight n (n+1-m)) l (𝓝 y)) (hp : 0 < y) (k : ℕ) :
    |limitTime y - limitTime (entry k) + k + m - 1| ≤ 8*(y-entry k) := by
  have hh := (entry_limit k).mono_left hl
  have hu := speed_zero.mono_left hl
  have hv : ∀ᶠ n in l, 0 < speed n := ((eventually_gt_atTop 0).filter_mono hl).mono
    fun _ hn => speed_pos hn
  have hs := ((((limit hu hv hy hp.ne').sub
    (limit hu hv hh (entry_estimate k).2.ne)).add_const (k:ℝ)).add_const (m:ℝ)).sub_const 1
  apply le_of_tendsto_of_tendsto hs.abs ((hy.sub hh).const_mul 8)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl,
    (eventually_ge_atTop (k+m)).filter_mono hl, hh.eventually (gt_mem_nhds (entry_estimate k).2),
    hy.eventually (lt_mem_nhds hp)] with n hn hm hx he
  exact flight_comparison hn (by omega) hx he

/-- Two positive exit limits at the same offset agree in reciprocal
coordinates to within eight times their combined displacement. -/
theorem common_time [NeBot l] [NeBot l'] (hl : l ≤ atTop) (hl' : l' ≤ atTop)
    (hx : Tendsto (fun n => flight n (n+1-m)) l (𝓝 x)) (hx' : 0 < x)
    (hy : Tendsto (fun n => flight n (n+1-m)) l' (𝓝 y)) (hy' : 0 < y) :
    |x⁻¹-y⁻¹| ≤ 8*(x+y) := by
  refine (reciprocal_gap hx' hy').trans ?_
  have h := ((entry_zero.const_mul 2).const_sub (x+y)).const_mul 8
  rw [mul_zero,sub_zero] at h
  apply ge_of_tendsto h
  filter_upwards with k
  obtain ⟨ha,hb⟩ := abs_le.mp (limiting_passage hl hx hx' k)
  obtain ⟨hc,hd⟩ := abs_le.mp (limiting_passage hl' hy hy' k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanLibrary.RealPassage
