module

public import LeanLibrary.ComplexDynamics.TransitAlignment.Slice

/-! TransitAlignment — History. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitAlignment

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

variable {L M : Ultrafilter ℕ} {Y : ℕ → ℂ}

theorem uniform_step (hl : (L : Filter ℕ) ≤ atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ (n:ℝ)/4 →
    raw L n z = forward (raw L (n+1) z) ∧ 1 < ‖raw L (n+1) z-1‖ := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (flat hl (show 0 < (1:ℝ)/32 by norm_num) (by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16:ℝ))] with n hn hm
  intro z hz
  obtain ⟨hv,hu⟩ := hn z (mem_closedBall_zero_iff.mpr (by push_cast;linarith))
  have hs : 1 < ‖raw L (n+1) z-1‖ := by
    have h₁ := norm_sub_norm_le (↑(n+1:ℕ):ℂ) z
    rw [norm_sub_rev,Complex.norm_natCast] at h₁
    have h₂ := norm_sub_norm_le (z-↑(n+1:ℕ)) (raw L (n+1) z)
    rw [norm_sub_rev _ (raw L (n+1) z)] at h₂
    have h₃ := norm_sub_norm_le (raw L (n+1) z) 1
    rw [norm_one] at h₃
    linarith [Nat.cast_nonneg (α := ℝ) (n+1),show (↑(n+1:ℕ):ℝ) = n+1 by push_cast;rfl]
  refine ⟨?_,hs⟩
  have hh : raw L (n+1) z - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  unfold raw
  rw [clock_step hl]
  exact transform hv hh

/-- An entire inverse history is selected by a single far enough observation.
No consistency of separately chosen solutions at different times is assumed. -/
theorem align (hl : (L : Filter ℕ) ≤ atTop)
    (hy : ∀ᶠ n : ℕ in atTop, Y n = forward (Y (n+1)) ∧ 1 < ‖Y (n+1)-1‖ ∧
      ‖Y n+n‖ ≤ (n:ℝ)/32) : ∃! z, ∀ᶠ n : ℕ in atTop, raw L n z = Y n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((match_slice hl).and ((uniform_step hl).and hy))
  obtain ⟨z,hz,he⟩ := (hN N le_rfl).1 _ (hN N le_rfl).2.2.2.2
  have ha : ∀ᶠ n : ℕ in atTop, raw L n z = Y n := by
    refine eventually_atTop.mpr ⟨N,?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n hn ih =>
      obtain ⟨_,hs,hy',hb,_⟩ := hN n hn
      obtain ⟨hr,hu⟩ := hs z (by linarith [Nat.cast_le (α := ℝ) |>.mpr hn])
      exact inverse_unique hu hb (hr.symm.trans (ih.trans hy'))
  refine ⟨z,ha,?_⟩
  intro w hw
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (difference hl w z)
  apply tendsto_const_nhds.congr'
  filter_upwards [ha,hw] with n h₁ h₂
  rw [h₁,h₂,sub_self]

end LeanLibrary.TransitAlignment
