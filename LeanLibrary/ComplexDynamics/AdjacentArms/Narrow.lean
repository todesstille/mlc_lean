module

public import LeanLibrary.ComplexDynamics.AdjacentArms.Arms

/-! AdjacentArms — Narrow. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentArms

open Complex Function Set Filter Metric Topology

open LeanLibrary.LiftedFamily LeanLibrary.OuterBridge LeanLibrary.PrimaryRotationSize
open LeanLibrary.PrimaryCubicUpper LeanLibrary.MeridianArc LeanLibrary.AdjacentCuts
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.CardioidPortrait
open LeanLibrary.HyperbolicComponents LeanLibrary.BottomCut LeanLibrary.TraceBarrier
open LeanLibrary.PeriodicDirections LeanLibrary.UnitFractionOrbit LeanLibrary.CriticalShot
variable {B R : ℝ} {n p m : ℕ} {x y a c : ℂ} {V : Set ℂ}

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
variable {α β : ℝ} {D : Set ℂ}

theorem narrow :
    ∃ B > 0, ∀ᶠ m : ℕ in atTop, ∀ a : ℂ, a.im = 0 → ‖a‖ < 1 →
    ∀ {α β p}, WakeData α β p (plane m a) →
    ∀ D, BoundedLimb (angle m a) D →
      D ⊆ angle m '' ball 0 B ∧ diam D ≤ 8*B / (m:ℝ)^2 := by
  obtain ⟨R,hR,hh⟩ := barriers
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let B := R+4
  have hb : 0 < B := by unfold B; positivity
  have hb' : 1 < B := by unfold B; linarith
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop (N+3),physical B,PhaseTargets.angle_small B one_pos,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))]
    with m hm hi hu hp
  intro a ha ha' α β p hw D hD
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+3 := ⟨m-3,by omega⟩
  have hc : plane (n+3) a ∈ closure mainCardioid := upper_cardioid ha.ge
  have hx : a ∈ closedBall (0:ℂ) B := mem_closedBall_zero_iff.mpr (by linarith)
  have he : plane (n+3) a ≠ plane (n+4) 0 := by
    rw [← (ends_eq n).1]
    intro he
    have := hi.1 hx (mem_closedBall_zero_iff.mpr (by simpa using hb'.le)) he
    simp [this] at ha'
  have hf : plane (n+3) a ≠ plane (n+2) 0 := by
    rw [← (ends_eq n).2]
    intro he
    have := hi.1 hx (mem_closedBall_zero_iff.mpr (by simpa using hb'.le)) he
    simp [this] at ha'
  obtain ⟨S,hs,hbS,hout⟩ := hN n (by omega) hw hc he hf a ha
    (lt_of_le_of_lt (abs_re_le_norm a) ha')
  have ht := cardioid_two hc (Tuning.vertex_frontier hw)
  obtain ⟨_,V,hV,hv,hc',hv',_⟩ := classify (x := angle (n+3) a) hw ht
  have hsub : S ⊆ ball a (R+2) := by
    intro z hz
    rw [mem_ball]
    have := dist_triangle z 0 a
    rw [dist_zero_right,dist_zero_left] at this
    linarith [mem_closedBall_zero_iff.mp (hbS hz)]
  have he' : closedBall a (R+2) ⊆ ball 0 B := by
    intro z hz
    rw [mem_ball_zero_iff]
    have := dist_triangle z a 0
    rw [dist_zero_right,dist_zero_right] at this
    unfold B
    linarith [mem_closedBall.mp hz]
  rw [hv _ hD]
  have hi' : InjOn (angle (n+3)) (ball a (R+2)) := by
    intro u hux v hvx heq
    have hs' := (ball_subset_closedBall.trans he').trans ball_subset_closedBall
    exact hi.1 (hs' hux) (hs' hvx) (congrArg param heq)
  have hi'' : AnalyticOnNhd ℂ (angle (n+3)) (closedBall a (R+2)) :=
    fun z hz => (hu _ (ball_subset_closedBall (he' hz))).2
  have hv'' : ∀ z ∈ closedBall a (R+2), angle (n+3) z ∈ V →
      z.im < a.im ∧ z ∉ S := by
    intro z _ hz
    have hz' : plane (n+3) z ∈ inner α β (plane (n+3) a) := by
      rw [← show param '' V = inner α β (plane (n+3) a) from hv']
      exact mem_image_of_mem _ hz
    have hneg : z.im < 0 := lt_of_not_ge fun h =>
      wake_misses_cardioid hw (upper_cardioid h) hz'.2
    exact ⟨hneg.trans_eq ha.symm,fun h => hout _ h hneg (inner_closed hw hz')⟩
  have hb'' : ∀ z ∈ ball a (R+2), ‖angle (n+3) z-angle (n+3) a‖ ≤ 4*B/((n+3:ℕ):ℝ)^2 := by
    intro z hz
    rw [← dist_eq_norm]
    have hz' := mem_ball_zero_iff.mp (he' (ball_subset_closedBall hz))
    exact (dist_triangle_right _ _ _).trans ((add_le_add (angle_radius hp hb hz')
      (angle_radius hp hb (ha'.trans hb'))).trans_eq (by ring))
  obtain ⟨hs',hd⟩ := hs.estimate hsub hi'' hi' (BoundedTransfer.connected_limb hV)
    hc' hv'' (by positivity) hb''
  exact ⟨hs'.trans (image_mono (inter_subset_left.trans (ball_subset_closedBall.trans he'))),
    hd.trans_eq (by ring)⟩

end LeanLibrary.AdjacentArms
