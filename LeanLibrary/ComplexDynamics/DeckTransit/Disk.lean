module

public import LeanLibrary.ComplexDynamics.DeckTransit.Affine

/-! A quantitative image disk for an injective perturbation of a translation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DeckTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- Control on the closed disk gives inclusion of a concentric open target disk. -/
theorem covers {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall z r))
    (hi : InjOn F (ball z r)) (hr : 0 < r)
    (he : ∀ t ∈ closedBall z r, ‖F t - (v+(t-z))‖ ≤ r/4) :
    ball v (r/2) ⊆ F '' ball z r := by
  have ho : IsOpen (F '' ball z r) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t,ht,rfl⟩
    have hh := ha t (ball_subset_closedBall ht)
    exact regular_image (isOpen_ball.mem_nhds ht) hh
      ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hh).mp ⟨_,isOpen_ball.mem_nhds ht,hi⟩)
  have hc := (isCompact_closedBall z r).image_of_continuousOn ha.continuousOn
  have hh : closure (F '' ball z r) ⊆ F '' closedBall z r :=
    closure_minimal (Set.image_mono ball_subset_closedBall) hc.isClosed
  refine (convex_ball v (r/2)).isPreconnected.subset_of_closure_inter_subset ho
    ⟨F z,?_,mem_image_of_mem _ (mem_ball_self hr)⟩ ?_
  · have e := he _ (mem_closedBall_self hr.le)
    rw [sub_self,add_zero] at e
    rw [mem_ball,dist_eq_norm];linarith
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := hh hy.1
    refine ⟨t,?_,rfl⟩
    have h := hy.2
    rw [mem_ball,dist_eq_norm] at h ⊢
    have hb := norm_sub_le (F t-v) (F t-(v+(t-z)))
    rw [show F t - v - (F t - (v+(t-z))) = t-z by ring] at hb
    linarith [he t ht]

theorem wide_disk {N : ℕ} (hl : r ≤ z.re) (hu : z.re+r ≤ N+1) :
    closedBall z r ⊆ wide N := by
  intro t ht
  have hh := abs_re_le_norm (t-z)
  rw [mem_closedBall,dist_eq_norm] at ht
  rw [sub_re] at hh
  exact ⟨by linarith [(abs_le.mp (hh.trans ht)).1],by linarith [(abs_le.mp (hh.trans ht)).2]⟩

end LeanLibrary.DeckTransit
