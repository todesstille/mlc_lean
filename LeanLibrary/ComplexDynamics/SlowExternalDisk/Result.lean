module

public import LeanLibrary.ComplexDynamics.SlowExternalDisk.Omitted

/-! SlowExternalDisk — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlowExternalDisk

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

def chart (a : ℂ) (G : ℂ → ℂ) := disk a ∘ externalPoint G

theorem chart_local (h : Data a G σ b C t) (hd : 1 < d)
    (hu : ‖u‖=1) (hn : u ≠ 1) (hp : u^d=u)
    (hs : 0 < s) (hl : d*s ≤ 1/8) (hi : (dynRay G u s).im < 0) :
    Disk (chart a G) (radiusPoint u s) (s/128) ∧
    ∀ X, imageRay a G X ∉ chart a G '' ball (radiusPoint u s) (s/128) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have H := disk_inside hu hs (show s ≤ 1/4 by nlinarith)
  have f : Disk (externalPoint G) (radiusPoint u s) (s/4) :=
    ⟨by positivity,(analytic_external h.series).mono H,(external_injective h.mem h.series).mono H⟩
  have ha : a ∉ externalPoint G '' ball (radiusPoint u s) (s/4) := by
    rintro ⟨w,hw,he⟩
    exact no_fixed h (H hw) he
  obtain ⟨hg,hq⟩ := local_chart h.win.shape f ha hi
  rw [show s/4/32=s/128 by ring] at hg hq
  refine ⟨hg,?_⟩
  rintro X ⟨w,hw,he⟩
  have hm := disk_inj h.win.shape (hq w hw) (no_pole h X) he
  have hh : w ∈ ball (radiusPoint u s) (s/4) := ball_subset_ball (by linarith) hw
  have he' := external_injective h.mem h.series (H hh)
    (ray_arg norm_one (scale_pos X)).1 hm
  rw [radiusPoint,one_mul] at he'
  exact avoid_positive hd hu hn hp hs hl hh (Real.exp_pos _) he'

def speed (C t : ℝ) := 512 * cost radius C t 1

/-- Derivative with respect to the input of the exterior series.
Multiplication by the height gives a uniform O(σ) bound. -/
theorem slow (h : Data a G σ b C t) (hd : 1 < d)
    (hu : ‖u‖=1) (hn : u ≠ 1) (hp : u^d=u)
    (hs : 0 < s) (hl : d*s ≤ 1/8) (hi : (dynRay G u s).im < 0)
    (hm : 1/2 ≤ ‖disk a (dynRay G u s)‖) :
    s*‖deriv (chart a G) (radiusPoint u s)‖ ≤ speed C t*σ := by
  obtain ⟨g,ha⟩ := chart_local h hd hu hn hp hs hl hi
  obtain ⟨n,hk⟩ := net h hm (unit h.win.shape hi).le
  have he := fourth g (ha n)
  change ‖imageRay a G n-chart a G (radiusPoint u s)‖ ≤ _ at hk
  unfold speed
  linarith

end LeanLibrary.SlowExternalDisk
