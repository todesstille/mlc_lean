module

public import LeanLibrary.ComplexDynamics.RootPetal.Synchronize

/-! RootPetal — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RootPetal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

variable {m k : ℕ} (d : Data n l C δ Y G)
include d

theorem Data.critical (hu : u ∈ ball (-1:ℂ) δ)
    (hm : 0 < m) (hr : 1 + (m:ℝ) + l < n-C) :
    ready n l m C δ Y u (plane n u) ∧ clock n m C δ Y u (plane n u) = 1 ∧
    printMark n m C δ Y u (plane n u) = 1 := by
  have hh : 1+(m:ℂ) ∈ gate n C δ u := by
    refine ⟨hu,?_,?_⟩ <;> rw [add_re,one_re,natCast_re]
    · exact lt_add_of_pos_right _ (by positivity)
    · linarith [Nat.cast_nonneg (α := ℝ) l]
  have hw := (d.width_bound hu).1
  have hv := (d.panel hu).clear.room
  have he : row n Y u (1+m) = advance n m u (plane n u) := by
    have hg : (1:ℂ) ∈ LeanLibrary.OrbitComparison.band (width n C u+1) :=
      ⟨one_mem,by rw [one_re];linarith⟩
    rw [row,← walk (d.panel hu) hg (n := m) (by
      rw [one_re];linarith [Nat.cast_nonneg (α := ℝ) l]),physicalPoint,comp_apply,
      (d.panel hu).clear.mark,affine_critical]
    rfl
  have hc := d.value hh he
  rw [add_sub_cancel_right] at hc
  refine ⟨⟨_,hh,by rw [add_re,one_re,natCast_re];exact hr,he⟩,hc,?_⟩
  rw [printMark,hc,← zero_add (1:ℂ),← Nat.cast_one,turn_shift]
  simp [turn]

theorem Data.short {M : ℝ} (hz : ready n l m C δ Y u z) (hw : ready n l k C δ Y u w)
    (hr : printMark n m C δ Y u z ∈ ball (0:ℂ) (3/2))
    (he : horn G u (printMark n m C δ Y u z) = printMark n k C δ Y u w)
    (hC : 0 < C) (hN : C+l+2*M+2 ≤ n)
    (ha : ‖clock n m C δ Y u z‖ ≤ M) (hb : ‖clock n k C δ Y u w‖ ≤ M) :
    ∃ i j : ℕ, i < j+(n+1) ∧ j < i+(n+1) ∧
      (quadraticMap (plane n u))^[n+1+i] z = (quadraticMap (plane n u))^[j] w := by
  have hu : u ∈ ball (-1:ℂ) δ := by obtain ⟨_,h,_⟩ := hz;exact h.1
  have ht := d.width_bound hu
  have h₁ := abs_le.mp ((abs_re_le_norm _).trans ha)
  have h₂ := abs_le.mp ((abs_re_le_norm _).trans hb)
  refine short_delay (d.panel hu) (d.read hz) (d.read hw) ?_ ?_ ?_ ?_
  · rw [multiplier_eq];exact d.domain hu hr
  · rw [multiplier_eq];exact he
  · linarith [Nat.cast_nonneg (α := ℝ) l]
  · push_cast;linarith

end LeanLibrary.RootPetal
