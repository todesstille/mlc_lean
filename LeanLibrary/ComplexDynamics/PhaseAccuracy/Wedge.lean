module

public import LeanLibrary.ComplexDynamics.PhaseAccuracy.Affine

/-! PhaseAccuracy — Wedge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseAccuracy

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
open LeanLibrary.AnalyticMotion

variable {J m : ℕ} {T : ℝ}

theorem precise_bound (hp : 0 < ε) (hs : ε ≤ 1) (hn : J+n = m) (ht : a⁻¹ = (m:ℂ)-t)
    (hc : ‖x‖ = 1/2) (hb : ‖w‖ ≤ 2*(J:ℝ)+1)
    (he : ‖y - ((R:ℂ)+x+(w+(n:ℂ)-x))‖ ≤
      overhead ε + ε * ‖w+(n:ℂ)-x-a⁻¹‖) :
    ‖y-a⁻¹-t‖ ≤ (overhead ε+|R|+6*(J:ℝ)+4) + ε * ‖t‖ := by
  subst m
  rw [ht,Nat.cast_add] at he ⊢
  rw [show w+(n:ℂ)-x-(J+n-t) = (w-(J:ℂ)-x)+t by ring] at he
  have hj : ‖(J:ℂ)‖ = J := by simp
  have hr : ‖(R:ℂ)‖ = |R| := by simp
  rw [show y-((J:ℂ)+n-t)-t =
    (y - ((R:ℂ)+x+(w+(n:ℂ)-x))) + ((R:ℂ)+(w-J)) by ring]
  apply le_trans (norm_add_le _ _)
  have hl : ‖w-(J:ℂ)-x+t‖ ≤ 3*(J:ℝ)+2+‖t‖ := by
    linarith [norm_sub_le w (J:ℂ),norm_sub_le (w-J) x,norm_add_le (w-J-x) t]
  have hi := mul_le_mul_of_nonneg_left hl hp.le
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*(J:ℝ)+2 by positivity)
  linarith [norm_sub_le w (J:ℂ),norm_add_le (R:ℂ) (w-J)]

theorem wedge (hp : 0 < ε) (hs₀ : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ h ∈ baseClass,
    ∀ t : ℂ, t.re ≤ -C → |t.im| ≤ (m:ℝ)-t.re →
    Input h (angle m t) ∧ orbit h (angle m t) m ∈ localDisk ∧
    ∃ v, orbit h (angle m t) m = tau (angle m t) (fixedPt h (angle m t)) v ∧
      ‖v-t‖ ≤ C + ε * ‖t‖ := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨J,d,hd,_,hm⟩ := mark_uniform q
  let C := max (1+reserve R D) (overhead ε+|R|+6*(J:ℝ)+4)
  have hc : 1+reserve R D ≤ C := le_max_left _ _
  have hc' : 1 ≤ C := by linarith [reserve_pos R D]
  let δ := min d (1 / (2*(J:ℝ)+2))
  have hd' : 0 < δ := lt_min hd (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt δ⁻¹
  refine ⟨C,hc',max M (2*J),?_⟩
  intro m hmn h hf t ht hi
  obtain ⟨ha,hne,hs⟩ := admissible hd'
    (hM.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hmn))) (by linarith : t.re ≤ 0) hi
  let a := angle m t
  have he : a⁻¹ = (m:ℂ)-t := inv_inv _
  have hr : (m:ℝ)+1+reserve R D ≤ a⁻¹.re := by rw [he,sub_re,natCast_re];linarith
  obtain ⟨_,p,hY⟩ := hm h hf a (ball_subset_ball (min_le_left _ _) ha) hne hs
  obtain ⟨l,hY',w,mark⟩ := hY m (by omega) hr
  let n := m-J
  have hn : J+n = m := by unfold n;omega
  have hz : w+(n:ℂ) ∈ wide m :=
    OrbitComparison.inside mark (by simp) (by
      rw [natCast_re,← Nat.cast_add,hn]; linarith)
  have hv := long_sample l mark hn.le
  rw [hn] at hv
  refine ⟨p.control.input,hv ▸ hY' hz,?_⟩
  let x := AbelSeam.midpoint
  have hx : x ∈ AbelSeam.strip := by norm_num [x,AbelSeam.strip,AbelSeam.midpoint]
  have hw : initial h a R x = (R:ℂ)+x := p.control.start.chart.normalized
  have hb : ‖a‖ < 1 / (2*(J:ℝ)+2) :=
    (show ‖a‖ < δ by simpa [mem_ball] using ha).trans_le (min_le_right _ _)
  have hu := affine_error hp p (show (m:ℝ)+reserve R D ≤ a⁻¹.re by linarith) hz hx
    (mark_bound mark.bounded norm_midpoint hb)
  rw [hw] at hu
  let y := extended h a (initial h a R) m (w+n)
  refine ⟨y-a⁻¹,?_,(precise_bound hp hs₀ hn he norm_midpoint mark.bounded hu).trans
    (add_le_add_left (le_max_right _ _) _)⟩
  have hp := CylinderProjection.period hne (fixedPt h a) (y-a⁻¹)
  rw [sub_add_cancel] at hp
  exact hv.symm.trans hp

end LeanLibrary.PhaseAccuracy
