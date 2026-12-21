module

public import LeanLibrary.ComplexDynamics.PeriodicRayExit.Result

/-! Part I §4. Uniform avoidance of the disk by rays landing above the real axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicDiskAvoidance

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

open LeanLibrary.ZeroRayBarrier

variable {p : ℕ} {c : ℂ}

open LeanLibrary.PeriodicRayExit

/-- Clamp depth to zero on the closed upper half-plane, including the pole. -/
def gauge (a z : ℂ) := 1-‖z-a‖/max ‖z-a‖ ‖z-conj a‖

theorem denom (h : Shape a σ) (z : ℂ) : 0 < max ‖z-a‖ ‖z-conj a‖ := by
  by_cases he : z=a
  · rw [he]; exact lt_of_lt_of_le (by rw [QuadrantDisks.separation h];linarith [h.pos])
      (le_max_right ..)
  exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (le_max_left ..)

theorem gauge_cont (h : Shape a σ) : Continuous (gauge a) := by
  have hc : Continuous (fun z : ℂ => ‖z-a‖) := by fun_prop
  exact continuous_const.sub (hc.div (hc.max (by fun_prop)) (fun z => (denom h z).ne'))

theorem gauge_eq (h : Shape a σ) (hi : z.im < 0) : gauge a z = depth a z := by
  have hh := unit h hi
  rw [disk,norm_div,div_lt_one (h.pos.trans_le (sep h hi))] at hh
  rw [gauge,max_eq_right hh.le,depth,disk,norm_div]

theorem off (h : Shape a σ) (hi : 0 ≤ z.im) : gauge a z = 0 := by
  have hm : ‖z-conj a‖ ≤ ‖z-a‖ := by
    have hh := QuadrantMotion.square (z := z) h
    nlinarith [h.pos,norm_nonneg (z-conj a),norm_nonneg (z-a)]
  have he := denom h z
  rw [max_eq_left hm] at he
  rw [gauge,max_eq_left hm,div_self he.ne',sub_self]

theorem trim {f : ℝ → ℝ} (hf : Continuous f) (hxy : x ≤ y)
    (h₁ : f y ≤ s) (h₂ : s ≤ r) (h₃ : r ≤ f x) :
    ∃ l ∈ Icc x y, ∃ k ∈ Icc l y, f l = r ∧ f k = s ∧
      ∀ w ∈ Icc l k, s ≤ f w ∧ f w ≤ r := by
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hxy hf.continuousOn ⟨h₁.trans h₂,h₃⟩
  have H (a b z : ℝ) : IsCompact (Icc a b ∩ f ⁻¹' {z}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨l,⟨hl,hl'⟩,hm⟩ := (H x y r).exists_isMaxOn ⟨q,hq,he⟩ continuousOn_id
  change f l = r at hl'
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hl.2 hf.continuousOn
    (show s ∈ Icc (f y) (f l) from ⟨h₁,hl'.symm ▸ h₂⟩)
  obtain ⟨k,⟨hk,hk'⟩,hn⟩ := (H l y s).exists_isMinOn ⟨u,hu,hu'⟩ continuousOn_id
  change f k = s at hk'
  refine ⟨l,hl,k,hk,hl',hk',?_⟩
  intro w hw
  constructor
  · by_contra! h
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hw.1 hf.continuousOn
      (show s ∈ Icc (f w) (f l) from ⟨h.le,hl'.symm ▸ h₂⟩)
    have he : k ≤ v := hn ⟨⟨hv.1,hv.2.trans (hw.2.trans hk.2)⟩,hv'⟩
    rw [show w=v by linarith [hw.2,hv.2],hv'] at h
    exact h.false
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' (hw.2.trans hk.2) hf.continuousOn
    (show r ∈ Icc (f y) (f w) from ⟨h₁.trans h₂,h.le⟩)
  have he : v ≤ l := hm ⟨⟨hl.1.trans (hw.1.trans hv.1),hv.2⟩,hv'⟩
  rw [show w=v by linarith [hw.1,hv.1],hv'] at h
  exact h.false

end LeanLibrary.PeriodicDiskAvoidance
