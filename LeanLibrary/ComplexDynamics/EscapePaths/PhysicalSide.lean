module

public import LeanLibrary.ComplexDynamics.EscapePaths.Charts

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.TowerBarrier LeanLibrary.HyperbolicComponents LeanLibrary.DigitChart

theorem Frame.upper (f : Frame d R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (hi : 0 ≤ z.im) :
    f.chart z ∈ baseSet := by
  have hc := chart_parent f.node hz hi
  obtain ⟨a,_,he,_⟩ := f.node.physical
  rw [he] at hc
  change param (f.chart z) ∈ mandelbrotSet
  exact (bounded_graph (p := chainPeriod f.ang d) (c := a)
    ((locus_interior (chainPeriod f.ang d)).trans interior_subset)).2 hc

theorem Frame.side (f : Frame d R) {z : ℂ}
    (hw : window [] (digitOf (f.ang d)) z ∈ ball (0:ℂ) R)
    (he : f.phase z ∉ baseSet) : z.im < 0 := by
  by_contra! hi
  apply he
  apply f.upper hw
  change 0 ≤ (((digitOf (f.ang d):ℂ)-z)⁻¹).im
  rw [inv_im,sub_im,intCast_im,zero_sub,neg_neg]
  exact div_nonneg hi (normSq_nonneg _)

variable {f₀ : ℕ → Frame d R}

/-- The final inverse fraction tends to zero locally uniformly, even if
the signs change infinitely often or earlier denominators grow faster. -/
theorem Divergent.small (h : Divergent f₀) (hR : 0 < R) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ L →
      window [] (digitOf ((f₀ n).ang d)) z ∈ ball (0:ℂ) R := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (h d le_rfl)
  filter_upwards [ht.eventually (eventually_gt_atTop (L+R⁻¹))] with n hn z hz
  let m := digitOf ((f₀ n).ang d)
  have he : ‖(m:ℂ)‖ = (((f₀ n).ang d).den:ℝ) := by
    rw [norm_intCast]; exact absolute_digit ((f₀ n).signed d le_rfl)
  have ha : R⁻¹ < ‖(m:ℂ)-z‖ := by
    have := norm_sub_norm_le (m:ℂ) z
    change L+R⁻¹ < (((f₀ n).ang d).den:ℝ) at hn
    linarith
  rw [mem_ball_zero_iff]
  change ‖((m:ℂ)-z)⁻¹‖ < R
  rw [norm_inv,← inv_inv R]
  exact inv_strictAnti₀ (inv_pos.mpr hR) ha

theorem Divergent.along (h : Divergent f₀) (hφ : Tendsto φ atTop atTop) :
    Divergent (fun n => f₀ (φ n)) :=
  fun i hi => (h i hi).comp hφ

theorem Divergent.physical (h : Divergent f₀) (hR : 0 < R)
    (he : ∀ L : ℝ, ∀ᶠ n in atTop, ∀ z ∈ escaping E n, ‖z‖ ≤ L →
      param ((f₀ n).phase z) ∉ mandelbrotSet) :
    Physical E (fun n => (f₀ n).phase) := by
  intro L
  filter_upwards [h.small hR L,he L] with n hs he z hz hb
  exact ⟨(f₀ n).side (hs z hb) (he z hz hb),he z hz hb⟩

end LeanLibrary.EscapePaths
