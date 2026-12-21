module

public import LeanLibrary.ComplexDynamics.PeriodicDiskAvoidance.Gauge

/-! PeriodicDiskAvoidance — Excursion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicDiskAvoidance

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

open LeanLibrary.ZeroRayBarrier

variable {p : ℕ} {c : ℂ}

open LeanLibrary.PeriodicRayExit

theorem excursion (h : Data a G σ b C t) (hd : 1 < d)
    (hu : ‖u‖=1) (hn : u ≠ 1) (hp : u^d=u)
    (hx : 0 < x) (hxy : x ≤ y) (hy : d*y ≤ 1/8)
    (hk : σ*(Real.log y-Real.log x) ≤ K) (hend : 0 ≤ (dynRay G u y).im)
    (hr : 2 ≤ r) (ha : barrier b C t K ≤ r) :
    dynRay G u x ∉ region a σ (2*r) := by
  intro hi
  have g := h.win.shape
  have hs := g.pos
  have he := hi.2
  have ht : r*σ ≤ 1/2 := by
    unfold depth at he
    linarith [norm_nonneg (disk a (dynRay G u x))]
  let f (z : ℝ) := gauge a (dynRay G u (Real.exp z))
  have hf : Continuous f := (gauge_cont g).comp
    ((ray_data h.series hu).1.comp_continuous Real.continuous_exp (fun s => Real.exp_pos s))
  have hy' := hx.trans_le hxy
  have hl : f (Real.log y) ≤ 2*σ := by
    unfold f
    rw [Real.exp_log hy',off g hend]; positivity
  have h₀ : r*σ ≤ f (Real.log x) := by
    unfold f
    rw [Real.exp_log hx,gauge_eq g hi.1]; nlinarith
  obtain ⟨l,hL,k,hM,hl',hk',hm⟩ :=
    trim hf (Real.log_le_log hx hxy) hl (mul_le_mul_of_nonneg_right hr hs.le) h₀
  have him (s) (hh : s ∈ Icc l k) : (dynRay G u (Real.exp s)).im < 0 := by
    by_contra! h'
    have hq : f s = 0 := off g h'
    linarith [(hm s hh).1]
  have hw (s) (hh : s ∈ Icc l k) : f s = 1-‖curve a G u s‖ := gauge_eq g (him _ hh)
  have hc : Arc a G u d l k := by
    refine ⟨hM.1,hd,hu,hn,hp,?_,him,?_⟩
    · have hq := Real.exp_le_exp.mpr hM.2
      rw [Real.exp_log hy'] at hq
      exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans hy
    intro s hh
    linarith [hw s hh,(hm s hh).2]
  have hq : σ*(k-l) ≤ K := by nlinarith [hL.1,hM.2]
  have hb := block h hc hq (by rw [← hw _ (right_mem_Icc.mpr hM.1),hk'])
  rw [← hw _ (left_mem_Icc.mpr hM.1),hl'] at hb
  exact hb.not_ge (mul_le_mul_of_nonneg_right ha hs.le)

end LeanLibrary.PeriodicDiskAvoidance
