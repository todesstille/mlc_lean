module

public import LeanLibrary.ComplexDynamics.HornAttraction.Petal

/-! HornAttraction — Drift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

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

variable {ν : ℕ} {u : ℂ}

def Petal.core (P : Petal ν u) := P.i '' rightOf P.R

theorem Petal.zero (P : Petal ν u) : 0 ∉ P.core := by
  rintro ⟨W,hW,he⟩
  exact P.nonzero W hW he

theorem Petal.drift (P : Petal ν u) (hw : w ∈ rightOf P.R) (n : ℕ) :
    w.re + (n:ℝ)/2 ≤ (P.B^[n] w).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ]
    linarith [P.move _ (P.abel.mapsTo.iterate n hw)]

theorem Petal.motion (P : Petal ν u) (hw : w ∈ rightOf P.R) (n : ℕ) :
    P.i (P.B^[n] w) = full^[n] (P.i w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',P.intertwine _ (P.abel.mapsTo.iterate n hw),ih,iterate_succ_apply']

theorem Petal.shrink (P : Petal ν u) (hx : x ∈ P.core) :
    Tendsto (fun n : ℕ => full^[n] x) atTop (𝓝 0) := by
  obtain ⟨w,hw,rfl⟩ := hx
  have hh : Tendsto (fun n => ‖P.B^[n] w‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (P.drift hw n).trans (re_le_norm _))
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const
        (by norm_num : (0:ℝ)<2)))
  have ht := ((tendsto_rpow_neg_atTop P.exponent).comp hh).const_mul ‖u‖
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine ht.congr (fun n => ?_)
  rw [← P.motion hw n,P.size _ (P.abel.mapsTo.iterate n hw)]
  rfl

theorem Petal.reverse_deriv (P : Petal ν u) (hs : avoidsMark P.core)
    (hw : w ∈ rightOf P.R) (hn : 0 < n) :
    ‖deriv P.i w‖ ≤ 12 * wall / (n:ℝ) := by
  let W := P.B^[n] w
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb : ball W ((n:ℝ)/2) ⊆ rightOf P.R := by
    intro z hz
    have hh := neg_le_abs (z-W).re
    have ha := (abs_re_le_norm (z-W)).trans_lt (by
      simpa only [dist_eq_norm] using mem_ball.mp hz : ‖z-W‖ < (n:ℝ)/2)
    rw [sub_re] at hh ha
    change P.R < w.re at hw
    change P.R < z.re
    have hg : w.re+(n:ℝ)/2 ≤ W.re := P.drift hw n
    linarith
  obtain ⟨H,hH,hi,he,hd⟩ := inverse_slope hs (half_pos hN) (P.analytic.mono hb)
    (fun z hz => mem_image_of_mem _ (hb hz)) (P.small _ hw) hn (P.motion hw n).symm
  have ht : full^[n] (P.i w) ∈ P.core :=
    (P.motion hw n) ▸ mem_image_of_mem _ (P.abel.mapsTo.iterate n hw)
  obtain ⟨h₁,h₂⟩ := unramified hs ht
  obtain ⟨S,hs',hs''⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero h₁).mpr h₂
  obtain ⟨hf,hγ⟩ := abel_bound P.diff P.abel P.near hw n
  have hg := (hH W (mem_ball_self (half_pos hN))).differentiableAt
  have hl : H ∘ P.B^[n] =ᶠ[𝓝 w] P.i := by
    have ho : IsOpen (rightOf P.R) := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds hw,(P.analytic w hw).continuousAt.preimage_mem_nhds hs',
      hf.continuousAt.preimage_mem_nhds (ball_mem_nhds W (half_pos hN)),
      (hg.comp w hf).continuousAt.preimage_mem_nhds
        (show S ∈ 𝓝 (H W) by rw [hi]; exact hs')] with z hz hi' hb' hh
    exact hs'' hh hi' ((he _ hb').trans (P.motion hz n))
  rw [← hl.deriv_eq,deriv_comp _ hg hf,norm_mul]
  exact (mul_le_mul hd hγ (norm_nonneg _) (by have := wall_gt; positivity)).trans
    (le_of_eq (by ring))

end LeanLibrary.HornAttraction
