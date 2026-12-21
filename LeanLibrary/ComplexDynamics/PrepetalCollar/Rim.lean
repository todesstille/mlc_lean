module

public import LeanLibrary.ComplexDynamics.SelectedInverse.Result

/-! The three-sided collar of a pre-petal core. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCollar
open LeanLibrary.SelectedInverse LeanLibrary.CriticalChartBox LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

variable {R P : ℝ}

def scale (z : ℂ) := max z.re |z.im|
def core (R : ℝ) := box (R+2) (R+2)
def side (R : ℝ) := {z | R ≤ scale z}
def rim (R : ℝ) := core R ∩ side R
def pin (R : ℝ) : ℂ := ↑(R+1)

theorem scale_cont : Continuous scale := continuous_re.max continuous_im.abs

theorem core_compact (R : ℝ) : IsCompact (core R) := by
  have he : core R = {z : ℂ | z ∈ band (R+2) ∧ |z.im| ≤ R+2} := by
    ext z
    exact and_assoc.symm
  rw [he]
  exact compact_band _ _

theorem core_iff : z ∈ core R ↔ z ∈ target ∧ scale z ≤ R+2 := by
  simp only [core,box,target,scale,mem_ofPred_eq,max_le_iff]

theorem real_rim (h : 2 ≤ R) {s : ℝ} (hl : R ≤ s) (hu : s ≤ R+2) :
    (s:ℂ) ∈ rim R := by
  simp only [rim,mem_inter_iff,core_iff,target,side,mem_ofPred_eq,scale,ofReal_re,ofReal_im,
    abs_zero,max_eq_left (show 0 ≤ s by linarith)]
  exact ⟨⟨by linarith,hu⟩,hl⟩

theorem big (h : 2 ≤ R) : (rim R).Nontrivial :=
  ⟨↑R,real_rim h le_rfl (by linarith),pin R,real_rim h (by linarith) (by linarith),
   by unfold pin;exact ofReal_injective.ne (by linarith)⟩

theorem rim_connected (h : 2 ≤ R) : IsPreconnected (rim R) := by
  let A := core R ∩ {z | R ≤ z.re}
  let B := core R ∩ {z | R ≤ z.im}
  let C := core R ∩ {z | z.im ≤ -R}
  have hh : rim R = A ∪ B ∪ C := by
    ext z
    simp only [rim,mem_inter_iff,side,scale,mem_ofPred_eq,le_max_iff,le_abs,A,B,C,
      mem_union,le_neg]
    tauto
  have hc : Convex ℝ (core R) := convex_box _ _
  let a := (R:ℂ) + (R:ℂ)*I
  let b := (R:ℂ) - (R:ℂ)*I
  have ha : a ∈ A ∩ B := by
    simp [A,B,a,core,box,abs_of_nonneg (show 0 ≤ R by linarith)]; linarith
  have hb : b ∈ A ∩ C := by
    simp [A,C,b,core,box,abs_of_nonneg (show 0 ≤ R by linarith)]; linarith
  rw [hh]
  exact IsPreconnected.union b (.inl hb.1) hb.2
    (IsPreconnected.union a ha.1 ha.2 (hc.inter (convex_halfSpace_re_ge _)).isPreconnected
      (hc.inter (convex_halfSpace_im_ge _)).isPreconnected)
    (hc.inter (convex_halfSpace_im_le _)).isPreconnected

theorem pin_in (h : 2 ≤ R) : rim R ∈ 𝓝 (pin R) := by
  have hz : scale (pin R) = R+1 := by
    simp [scale,pin,max_eq_left (show 0 ≤ R+1 by linarith)]
  have he : 1 < (pin R).re := by simp [pin];linarith
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds he),
    scale_cont.continuousAt.eventually (Ioo_mem_nhds
      (show R < scale (pin R) by linarith) (show scale (pin R) < R+2 by linarith))]
    with z ha hb
  exact ⟨core_iff.mpr ⟨ha.le,hb.2.le⟩,hb.1.le⟩

end LeanLibrary.PrepetalCollar
