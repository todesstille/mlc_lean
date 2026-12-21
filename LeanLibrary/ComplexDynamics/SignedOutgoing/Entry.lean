module

public import LeanLibrary.ComplexDynamics.SignedOutgoing.Time

/-! SignedOutgoing — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOutgoing

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

open LeanLibrary.OutgoingStripDisk
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SignedOrbit
open LeanLibrary.FamilyReturn LeanLibrary.CoherentPanel LeanLibrary.ExteriorCylinder
open LeanLibrary.SignedFatouSheet LeanLibrary.LiftSeam LeanLibrary.SheetVertex
open scoped ComplexConjugate
variable {d : Profile} {μ δ : ℝ} {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}

def Fits (C : ℝ) (j m : ℕ) :=
  ∀ f ∈ baseClass, ∀ t ∈ zone j, ∀ U, Normalized f (angle m t) ((angle m t)⁻¹.re-C+1) U →
    Covered f U j m t ∧
      ∀ w ∈ ball (center m) (8*(j:ℝ)), 1 < w.re ∧ w.re < (angle m t)⁻¹.re-C+1

theorem enter_right (e : Pick d l μ C δ L R Y) (hf : Based f V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (g : Fits C j m) (ht : phase m a ∈ zone j)
    (hz : ‖reciprocal f z-phase m a‖ ≤ (j:ℝ)/2) :
    Entry f (Y f V a s) a z C m j := by
  obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ ha hn hr _ hs
  have he : angle m (phase m a) = a := by
    rw [angle,phase,ite_eq_left (SectorAtlas.positive hn hr),sub_sub_cancel,inv_inv]
  have h := g f hf.base _ ht
  rw [he] at h
  obtain ⟨c,hc⟩ := h _ x.panel.clear.toNormalized
  obtain ⟨w,hw,h₁,h₂⟩ := c.enter hf.base hz
  have hp : 0 ≤ a⁻¹.re := by
    rw [inv_re];exact div_nonneg ((abs_nonneg _).trans hr) (normSq_nonneg _)
  exact ⟨w,hw,(hc _ hw).1,by rw [abs_of_nonneg hp]; exact (hc _ hw).2,h₁,h₂⟩

theorem flip_phase (hn : a ≠ 0) (hr : |a.im| ≤ -a.re) (m : ℕ) :
    phase m (angleMirror a) = conj (phase m a) := by
  have h : ¬ 0 < a.re := by linarith [abs_nonneg a.im]
  have hh : 0 < (angleMirror a).re := SectorAtlas.positive
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hr)
  rw [phase,phase,ite_eq_left hh,ite_eq_right h,angleMirror,inv_neg,map_add,
    map_natCast,map_inv₀,sub_neg_eq_add]

theorem enter (e : Pick d l μ C δ L R Y) (hf : Based f V)
    (ha : a ∈ ball (0:ℂ) δ) (hh : sector a) (hs : Sign s)
    (g : Fits C j m) (ht : phase m a ∈ zone j)
    (hz : ‖reciprocal f z-phase m a‖ ≤ (j:ℝ)/2) :
    Entry f (surface Y f V a s) a z C m j := by
  obtain ⟨hn,hr⟩ := hh
  by_cases hp : 0 < a.re
  · rw [surface,ite_eq_left hp]
    rw [abs_of_pos hp] at hr
    exact enter_right e hf ha hn hr hs g ht hz
  rw [abs_of_nonpos (le_of_not_gt hp)] at hr
  have ht' : phase m (angleMirror a) ∈ zone j := by
    rw [flip_phase hn hr,zone,mem_closedBall,dist_eq_norm,
      show -(16*(j:ℂ)) = conj (-(16*(j:ℂ))) by simp [map_ofNat],← map_sub,norm_conj]
    exact mem_closedBall_iff_norm.mp ht
  have he : ‖reciprocal (mirror f) (conj z)-phase m (angleMirror a)‖ =
      ‖reciprocal f z-phase m a‖ := by
    rw [mirror_time hf.base,flip_phase hn hr,← map_sub,norm_conj]
  obtain ⟨w,hw,hl,hb,hu,hd⟩ := enter_right e (mirror_based hf)
    (by simpa [angleMirror,mem_ball_zero_iff] using ha)
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hr) hs g ht' (he.trans_le hz)
  have hc : ‖conj w - center m‖ = ‖w-center m‖ := by
    have hh := norm_conj (w-center m)
    simpa only [map_sub,show conj (center m) = center m by simp [OutgoingStripDisk.center]] using hh
  rw [he] at hd
  rw [mirror_reciprocal,abs_neg] at hb
  refine ⟨conj w,mem_ball_iff_norm.mpr (hc.trans_lt (mem_ball_iff_norm.mp hw)),?_,?_,?_,hc.trans_le hd⟩
  · rwa [conj_re]
  · rwa [conj_re]
  rw [surface,ite_eq_right hp,mirror,starRingEnd_self_apply,SignedFamily.opposite,hu,starRingEnd_self_apply]

end LeanLibrary.SignedOutgoing
