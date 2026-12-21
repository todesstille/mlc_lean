module

public import LeanLibrary.ComplexDynamics.PeriodicRayExit.Propagation

/-! PeriodicRayExit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicRayExit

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

theorem must_exit (hc : 0 < c.im) (hF : ContinuousOn F (Ioi 0)) (hr : 1 < R)
    (he : ∀ s > 0, (quadraticMap c)^[p] (F s) = F (R*s)) (hx : 0 < x)
    (h₀ : ∀ i < p, ((quadraticMap c)^[i] (F x)).im < 0)
    (hl : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 z)) (hz : 0 < z.im) :
    ∃ s ∈ Icc x (R*x), 0 ≤ (F s).im := by
  by_contra! h
  have ht := continuous_im.continuousAt.tendsto.comp hl
  obtain ⟨s,hs,hq⟩ := ((ht.eventually (lt_mem_nhds hz)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hx))).exists
  have hp := zero_lt_one.trans hr
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hq.1 hx) (inv_lt_one_of_one_lt₀ hr)
  have hi : x/R^m < s := by
    rw [inv_pow] at hm
    rw [div_eq_mul_inv,mul_comm]
    exact (lt_div_iff₀ hx).mp hm
  have hj : s ≤ R*x := hq.2.le.trans (le_mul_of_one_le_left hx.le hr.le)
  exact (propagate hc hF hr he hx h₀ h m s ⟨hi.le,hj⟩).not_ge (le_of_lt hs)

theorem periodic_exit (h : Data a G σ b C t) (hn : 0 < p) (hu : ‖u‖=1)
    (hp : u^(2^p : ℕ)=u) (hl : Lands G u z) (hz : 0 < z.im) (hx : 0 < x)
    (h₀ : ∀ i < p, ((step a)^[i] (dynRay G u x)).im < 0) :
    ∃ s ∈ Icc x ((2:ℝ)^p*x), 0 ≤ (dynRay G u s).im := by
  refine must_exit h.win.shape.up (ray_data h.series hu).1
    (one_lt_pow₀ (by norm_num) hn.ne') ?_ hx h₀ hl hz
  intro s hs
  rw [ray_iterate h.series hu hs,squareIter,hp]

end LeanLibrary.PeriodicRayExit
