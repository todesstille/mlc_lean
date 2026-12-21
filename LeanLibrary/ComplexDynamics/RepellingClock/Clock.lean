module

public import LeanLibrary.ComplexDynamics.RepellingClock.Step

/-! RepellingClock — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingClock

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess

structure Clock where
  P : Access
  R : ℝ
  deep : P.cut ≤ R
  Φ : ℂ → ℂ
  abel : Dynamics.IsAbelFatouCoordOn (step P) Φ (rightOf R)
  chords : ∀ z ∈ rightOf R, ∀ w ∈ rightOf R,
    ‖Φ z - Φ w - (z - w)‖ ≤ 1 / 2 * ‖z - w‖
  near : ∀ z ∈ rightOf R, ‖deriv Φ z - 1‖ ≤ 1 / 2
  normalized_step : Tendsto (fun z => P.a / z - P.a / full z) (𝓝[≠] (0 : ℂ)) (𝓝 1)

theorem clock_exists : Nonempty Clock := by
  obtain ⟨P,hP⟩ := normalized
  obtain ⟨s,hs,M,hM,he⟩ := estimate P hP
  obtain ⟨R,Φ,hr,hb,hc,hn⟩ := Dynamics.exists_isAbelFatouCoordOn_halfPlane
    (P.cut_pos.trans_le hs) hM zero_lt_one (step_analytic P hs).differentiableOn he
  exact ⟨⟨P,R,hs.trans hr.le,Φ,hb,hc,hn,hP⟩⟩

variable (B : Clock)

theorem Clock.compare (hz : z ∈ rightOf B.R) (hw : w ∈ rightOf B.R) :
    dist z w / 2 ≤ dist (B.Φ z) (B.Φ w) ∧ dist (B.Φ z) (B.Φ w) ≤ 3 * dist z w / 2 := by
  have hh := B.chords _ hz _ hw
  have h₁ := norm_sub_norm_le (z-w) (B.Φ z - B.Φ w)
  rw [norm_sub_rev (z-w)] at h₁
  have h₂ := norm_sub_norm_le (B.Φ z - B.Φ w) (z-w)
  simp only [dist_eq_norm]
  constructor <;> linarith

theorem Clock.open_image (ho : IsOpen U) (hu : U ⊆ rightOf B.R) : IsOpen (B.Φ '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have ha := B.abel.analyticOnNhd _ (hu hz)
  have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨_,B.abel.isOpen.mem_nhds (hu hz),B.abel.injOn⟩
  rw [← ha.hasStrictDerivAt.map_nhds_eq hn]
  exact mem_map.mpr (mem_of_superset (ho.mem_nhds hz) (subset_preimage_image _ _))

theorem Clock.margin (hr : 0 < r) (hz : B.R + 2*r < z.re) :
    ball (B.Φ z) r ⊆ B.Φ '' rightOf B.R := by
  have hp : 0 < 2*r := by positivity
  have hs : closedBall z (2*r) ⊆ rightOf B.R := by
    intro w hw
    have hh := mem_closedBall.mp hw
    rw [dist_comm,dist_eq_norm] at hh
    have he := (re_le_norm (z-w)).trans hh
    rw [sub_re] at he
    change B.R < w.re
    linarith
  have hv := ball_subset_closedBall.trans hs
  have h₁ := B.open_image isOpen_ball hv
  have h₂ := ((isCompact_closedBall _ _).image_of_continuousOn
    (B.abel.analyticOnNhd.continuousOn.mono hs)).isClosed.isOpen_compl
  apply Subset.trans _ (image_mono hv)
  apply IsPreconnected.subset_left_of_subset_union h₁ h₂
  · exact disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  · intro y hy
    by_cases h : y ∈ B.Φ '' closedBall z (2*r)
    · obtain ⟨w,hw,rfl⟩ := h
      have hh := (B.compare (hs hw) (hs (mem_closedBall_self hp.le))).1
      exact Or.inl ⟨w,mem_ball.mpr (by linarith [mem_ball.mp hy]),rfl⟩
    exact Or.inr h
  · exact ⟨_,mem_ball_self hr,mem_image_of_mem _ (mem_ball_self hp)⟩
  · exact isPreconnected_ball

end LeanLibrary.RepellingClock
