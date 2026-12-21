module

public import LeanLibrary.ComplexDynamics.PeriodicDiskAvoidance.Excursion

/-! PeriodicDiskAvoidance — Result. -/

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

theorem power (hp : 3 ≤ p) : (8:ℝ) ≤ 2^p :=
  calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

theorem height (h : Data a G σ b C t) (hu : ‖u‖=1) (hx : 0 < x) (hp : 3 ≤ p)
    (hy : y ≤ (2:ℝ)^p*x)
    (hb : ‖(step a)^[4*p] (dynRay G u x)‖ ≤ 2) :
    ((2^p:ℕ):ℝ)*y ≤ 1/8 := by
  have hh : ‖squareIter (4*p) u‖ = 1 := by simp [squareIter,hu]
  have hi := (size h.series hh (show 0 < (2:ℝ)^(4*p)*x by positivity)).1
  unfold step at hb
  rw [ray_iterate h.series hu hx] at hb
  have hz : (2:ℝ)^(4*p)*x ≤ 6 := by linarith [Real.add_one_le_exp ((2:ℝ)^(4*p)*x)]
  rw [mul_comm 4 p,pow_mul] at hz
  have hd : (2:ℝ)^p*((2:ℝ)^p*x) ≤ 1/8 := by
    have hh : 48 ≤ ((2:ℝ)^p)^2 := by nlinarith [power hp]
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((2:ℝ)^p)^2*x by positivity)]
  push_cast
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hd

theorem duration (hs : 0 < σ) (hx : 0 < x) (hy : y ≤ (2:ℝ)^p*x) (hxy : x ≤ y)
    (hk : p*σ ≤ K) : σ*(Real.log y-Real.log x) ≤ K := by
  have he := Real.log_le_log (hx.trans_le hxy) hy
  rw [Real.log_mul (by positivity) hx.ne',Real.log_pow] at he
  have hi : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hm : Real.log y - Real.log x ≤ p := by linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg p)]
  exact (mul_le_mul_of_nonneg_left hm hs.le).trans (by rwa [mul_comm])

def outer (b C t K : ℝ) :=
  max (max 32 C + buffer C (4*K)) (2*max 2 (barrier b C t K))

theorem region_mono (hs : 0 < σ) (hr : r ≤ L) : region a σ L ⊆ region a σ r :=
  fun _ hz => ⟨hz.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr hs.le) hz.2⟩

/-- Uniform in the period, the direction and the landing point. -/
theorem avoid (h : Data a G σ b C t) (hp : 3 ≤ p) (hk : p*σ ≤ K)
    (hu : ‖u‖=1) (hn : u ≠ 1) (hd : u^(2^p:ℕ)=u)
    (hl : Lands G u z) (hz : 0 < z.im) (hx : 0 < x) :
    dynRay G u x ∉ region a σ (outer b C t K) := by
  intro hi
  have g := h.win.shape
  have he := region_mono g.pos (le_max_left ..) hi
  have hi' := region_mono g.pos (le_max_right ..) hi
  have hs (i : ℕ) (h₀ : i ≤ 4*p) :
      (step a)^[i] (dynRay G u x) ∈ region a σ (max 32 C) := by
    apply persist g he (le_max_left ..) h.win.high (le_max_right ..)
    have hq := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 4*p by exact_mod_cast h₀) g.pos.le
    linarith
  obtain ⟨y,hy,hout⟩ := periodic_exit h (by omega : 0 < p) hu hd hl hz hx
    (fun i hq => (hs i (by omega)).1)
  have hb := (neighbors g (hs (4*p) le_rfl) (le_max_left ..) h.win.high (le_max_right ..)).1.bound
  have hdeg : 1 < (2^p:ℕ) := one_lt_pow₀ (by norm_num) (by omega)
  exact excursion h hdeg hu hn hd hx hy.1 (height h hu hx hp hy.2 hb)
    (duration g.pos hx hy.2 hy.1 hk) hout (le_max_left ..) (le_max_right ..) hi'

theorem dividing (h : Data a G σ b C t) (hp : 3 ≤ p) (hk : p*σ ≤ K)
    (hu : ‖u‖=1) (hd : u^(2^p:ℕ)=u)
    (hl : Lands G u (1-a)) (hx : 0 < x) :
    dynRay G u x ∉ region a σ (outer b C t K) := by
  have hz : 0 < (1-a).im := by rw [sub_im,one_im,h.win.shape.im];linarith [h.win.shape.pos]
  apply avoid h hp hk hu _ hd hl hz hx
  rintro rfl
  exact hz.not_ge (landing_lower hl (zero_ray_fourth h.mem h.win.shape.up h.series))

end LeanLibrary.PeriodicDiskAvoidance
