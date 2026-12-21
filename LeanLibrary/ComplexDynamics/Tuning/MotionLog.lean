module

public import LeanLibrary.ComplexDynamics.Tuning.Motion
public import LeanLibrary.ComplexDynamics.RepellingDisk.Result

/-! Coherent lifts of logarithmic stretch under holomorphic motions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.RepellingDisk
variable {t w : ℂ}

variable {A : ℂ → ℂ ≃ₜ ℂ}

/-- The logarithm is normalized in the motion parameter. Joint continuity
is only needed to compare two lifts at neighboring phase points. -/
structure MovingPlane (A : ℂ → ℂ ≃ₜ ℂ) : Prop where
  start : (A 0 : ℂ → ℂ) = id
  analytic : ∀ z, DifferentiableOn ℂ (fun t => A t z) (closedBall 0 1)
  uniform : ∀ z : ℂ, ∀ ε > 0, ∃ δ > 0, ∀ t : ℂ, ‖t‖ ≤ 1 →
    ∀ y, ‖y-z‖ < δ → ‖A t y-A t z‖ < ε

theorem MovingPlane.joint (h : MovingPlane A) :
    Continuous (fun p : ℂ × ↥(closedBall (0:ℂ) 1) => A p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z,t⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hu⟩ := h.uniform z _ (half_pos he)
  have hc : Continuous (fun p : ℂ × ↥(closedBall (0:ℂ) 1) => A p.2 z) :=
    (h.analytic z).continuousOn.domRestrict.comp continuous_snd
  filter_upwards [continuous_fst.continuousAt (ball_mem_nhds z hd),
    hc.continuousAt (ball_mem_nhds (A t z) (half_pos he))] with p hp hp'
  refine lt_of_le_of_lt (dist_triangle _ (A p.2 z) _) (lt_of_lt_of_eq
    (add_lt_add ?_ (mem_ball.mp hp')) (add_halves ε))
  rw [dist_eq_norm]
  exact hu _ (mem_closedBall_zero_iff.mp p.2.property) _ (by rwa [← dist_eq_norm])

def stretch (A : ℂ → ℂ ≃ₜ ℂ) (x z t : ℂ) := (A t z-A t x)/(z-x)

theorem MovingPlane.lift (h : MovingPlane A) (hn : z ≠ x) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      ∀ t ∈ ball (0:ℂ) 1, Complex.exp (L t) = stretch A x z t := by
  have hd : DifferentiableOn ℂ (stretch A x z) (ball 0 1) :=
    (((h.analytic z).sub (h.analytic x)).div_const _).mono ball_subset_closedBall
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    disk_simply_connected isOpen_ball hd.continuousOn (by
      rintro ⟨t,_,ht⟩
      exact div_ne_zero (sub_ne_zero.mpr ((A t).injective.ne hn)) (sub_ne_zero.mpr hn) ht)
  have ha := log_analytic isOpen_ball hL (hd.congr (fun _ ht => he ht))
  refine ⟨fun t => L t - L 0,ha.differentiableOn.sub_const _,sub_self _,?_⟩
  have h0 : Complex.exp (L 0) = 1 := (he (mem_ball_self one_pos)).trans (by
    simp [stretch,h.start,div_self (sub_ne_zero.mpr hn)])
  intro t ht
  rw [Complex.exp_sub,h0,div_one]
  exact he ht

theorem MovingPlane.lift_continuous (h : MovingPlane A) {L : ℂ → ℂ → ℂ}
    (hl : ∀ z ≠ x, DifferentiableOn ℂ (L z) (ball 0 1) ∧ L z 0 = 0 ∧
      ∀ t ∈ ball (0:ℂ) 1, Complex.exp (L z t) = stretch A x z t)
    (ht : ‖t‖ < 1) (hz : z ≠ x) : ContinuousAt (fun y => L y t) z := by
  let Q (y s : ℂ) := stretch A x y s / stretch A x z s
  have hn (s : ℂ) : stretch A x z s ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ((A s).injective.ne hz)) (sub_ne_zero.mpr hz)
  have hc (p : ↥(closedBall (0:ℂ) 1)) :
      ContinuousAt (fun w : ℂ × ↥(closedBall (0:ℂ) 1) => Q w.1 w.2) (z,p) := by
    have hh (a : ℂ) : Continuous (fun w : ℂ × ↥(closedBall (0:ℂ) 1) => A w.2 a) :=
      (h.analytic a).continuousOn.domRestrict.comp continuous_snd
    exact ((h.joint.continuousAt.sub (hh x).continuousAt).div
      (continuous_fst.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr hz)).div
      (((hh z).continuousAt.sub (hh x).continuousAt).div_const _) (hn _)
  have hs : ∀ᶠ y in 𝓝 z, ∀ s ∈ closedBall (0:ℂ) 1, Q y s ∈ slitPlane := by
    have he : ∀ᶠ y in 𝓝 z, ∀ p : ↥(closedBall (0:ℂ) 1), p ∈ univ → Q y p ∈ slitPlane := by
      refine isCompact_univ.eventually_forall_of_forall_eventually (fun p _ => ?_)
      exact hc p (isOpen_slitPlane.mem_nhds (by simp [Q,div_self (hn _)]))
    exact he.mono fun y hy s h' => hy ⟨s,h'⟩ trivial
  have ht' := mem_ball_zero_iff.mpr ht
  have hq : ContinuousAt (fun y => Q y t) z :=
    (((A t).continuous.continuousAt.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz)).div_const _
  have hh := (continuousAt_clog (hs.self_of_nhds t (ball_subset_closedBall ht'))).comp (f:=fun y => Q y t) hq
  refine (hh.add (continuousAt_const (y:=L z t))).congr ?_
  filter_upwards [hs,isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz] with y hy hy'
  have ha := hl y hy'
  have hb := hl z hz
  have he (s) (hs : s ∈ ball (0:ℂ) 1) :
      Complex.exp (L y s - L z s) = Q y s := by rw [Complex.exp_sub,ha.2.2 _ hs,hb.2.2 _ hs]
  have hsub := ha.1.continuousOn.sub hb.1.continuousOn
  have hlog := (continuous_exp.comp_continuousOn hsub).clog
    (fun s hs => by rw [comp_apply,Pi.sub_apply,he _ hs]; exact hy s (ball_subset_closedBall hs))
  have hr := log_rigid isPreconnected_ball hsub hlog
    (fun s _ => (Complex.exp_log (Complex.exp_ne_zero _)).symm)
    (mem_ball_self one_pos) (by simp [ha.2.1,hb.2.1])
  have ht'' : L y t-L z t = Complex.log (Complex.exp (L y t-L z t)) := hr ht'
  rw [he _ ht'] at ht''
  exact (sub_eq_iff_eq_add.mp ht'').symm

end LeanLibrary.Tuning
