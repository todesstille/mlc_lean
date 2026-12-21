module

public import LeanLibrary.ComplexDynamics.EscapePaths.Tip

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

/-- The translation argument of LavaursAccess.confinement applied at
the boundary point -1/2, using the new postcritical pullback bound. -/
theorem tip_confinement :
    ∃ b > (0:ℝ), ∀ S : Set ℂ, IsPreconnected S →
      (∀ w ∈ S, dist (trace w) tip < b) → ∃ C : ℝ, ∀ w ∈ S, ‖w‖ ≤ C := by
  have hn : tip ≠ 1/2 := by norm_num
  obtain ⟨B,hB,r,hr,hstrip⟩ := TransitEnds.near_regular hn
  obtain ⟨a,ha,hA⟩ := small_image continuous_trace trace_countableFibers
    (isCompact_closedBall (0:ℂ) B) zero_lt_one
  obtain ⟨δ,hδ,hd⟩ := tip_pullback ha
  refine ⟨min r δ,lt_min hr hδ,fun S hp hh => ?_⟩
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,fun _ hw => False.elim (h ▸ hw : _ ∈ (∅ : Set ℂ))⟩
  obtain ⟨N,hl⟩ := exists_nat_gt (x.re+1)
  have he (z : ℂ) (hz : z ∈ S) : z.re < N := by
    by_contra! h
    obtain ⟨v,hv,hv'⟩ := hp.intermediate_value hx hz continuous_re.continuousOn
      (show (N:ℝ) ∈ Icc x.re z.re from ⟨by linarith,h⟩)
    let T := (fun z : ℂ => z-N) '' S
    have ht : IsPreconnected T := hp.image _ (by fun_prop)
    have hm : v-N ∈ T := mem_image_of_mem _ hv
    have hb : v-N ∈ closedBall (0:ℂ) B := by
      apply mem_closedBall_zero_iff.mpr
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simpa [hv'] using (hstrip v (lt_min_iff.mp (hh v hv)).1).2
    have hu := hd N _ (ht.image trace continuous_trace.continuousOn)
      (by
        rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
        rw [TransitEnds.iterate,sub_add_cancel]
        exact (lt_min_iff.mp (hh w hw)).2)
    have hd' := hA T _ ht hm hb (fun _ hw => hu _ (mem_image_of_mem _ hm)
      _ (mem_image_of_mem _ hw)) _ (mem_image_of_mem _ hx)
    change dist (x-N) (v-N) < 1 at hd'
    rw [dist_sub_right,dist_comm,dist_eq_norm] at hd'
    have h₀ := (re_le_norm _).trans_lt hd'
    rw [sub_re,hv'] at h₀
    linarith
  refine ⟨N+2*B,fun w hw => (norm_le_abs_re_add_abs_im w).trans ?_⟩
  obtain ⟨h₁,h₂⟩ := hstrip w (lt_min_iff.mp (hh w hw)).1
  have h₃ : |w.re| ≤ N+B := abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) N],by linarith [he w hw]⟩
  linarith

end LeanLibrary.EscapePaths
