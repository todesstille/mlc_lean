module

public import LeanLibrary.ComplexDynamics.QuadrantDisks.Region

/-! QuadrantDisks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantDisks

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

theorem neighbors (h : Shape a σ) (hz : z ∈ region a σ L) (hl : 32 ≤ L)
    (hc : (param a).im ≤ C*σ^3) (hk : C ≤ L) :
    Point 2 z ∧ Point 2 (step a z) := by
  have hp : 0 < L := by linarith
  have hb : ‖z-a‖ ≤ 1/16 :=
    (width h hz hp).1.le.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hr := abs_le.mp ((abs_re_le_norm _).trans hb)
  rw [sub_re] at hr
  have he : 1/4 < z.re := by linarith [hr.1,h.left]
  have hn := norm_sub_norm_le z a
  have hv : ‖z‖ ≤ 2 := by linarith [h.norms.1]
  refine ⟨⟨by linarith,hz.1,hv⟩,?_⟩
  have hw : ‖step a z-a‖ ≤ 1/4 := by
    have hu : step a z-a = (z-a)*(z+a) := by unfold step quadraticMap param; ring
    rw [hu,norm_mul]
    have hj : ‖z+a‖ ≤ 4 := by linarith [norm_add_le z a,h.norms.1]
    exact (mul_le_mul hb hj (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have hh := abs_le.mp ((abs_re_le_norm _).trans hw)
    rw [sub_re] at hh
    linarith [hh.1,h.left]
  · have hs := h.pos
    have h₁ := floor_depth h hz hp
    have h₂ : (param a).im ≤ L*σ^2/8 := by
      calc
        _ ≤ L*σ^3 := hc.trans (mul_le_mul_of_nonneg_right hk (by positivity))
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h.small (show 0 ≤ L*σ^2 by positivity)]
    simp only [step,quadraticMap,add_im,pow_two,mul_im]
    nlinarith [hz.1]
  linarith [norm_sub_norm_le (step a z) a,h.norms.1]

def buffer (C K : ℝ) := (432+2*C)*(1+K)

theorem persist (h : Shape a σ) (hz : z ∈ region a σ (L+buffer C K))
    (hl : 32 ≤ L) (hc : (param a).im ≤ C*σ^3) (hk : C ≤ L)
    (hm : m*σ ≤ K) :
    (step a)^[m] z ∈ region a σ L := by
  have hs := h.pos
  have hp := pos_of_mul_pos_left (h.up.trans_le hc) (pow_nonneg hs.le _)
  have ht : 0 ≤ K := le_trans (by positivity) hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have hb : 0 ≤ buffer C K := by unfold buffer; positivity
      exact ⟨hz.1,lt_of_le_of_lt (by nlinarith) hz.2⟩
    | succ n =>
      let Z := fun i : ℕ => (step a)^[i] z
      have hw : ∀ i ≤ n, Point 2 (Z i) ∧ Point 2 (Z (i+1)) := by
        intro i hi
        have hh := ih i (by omega) ((mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show i ≤ n+1 by omega)) hs.le).trans hm)
        rw [show Z (i+1) = step a (Z i) from iterate_succ_apply' ..]
        exact neighbors h hh hl hc hk
      have hg : Segment a 2 Z (n+1) := by
        refine ⟨?_,fun i _ => iterate_succ_apply' ..⟩
        intro i hi
        by_cases he : i ≤ n
        · exact (hw i he).1
        rw [show i = n+1 by omega]
        exact (hw n le_rfl).2
      have hd := (sum_drift h hg hc).2
      have hq : depth a (Z 0) - depth a (Z (n+1)) ≤ buffer C K*σ := by
        apply hd.trans
        unfold buffer
        nlinarith [mul_le_mul_of_nonneg_left hm
          (show 0 ≤ (432+2*C)*σ by positivity)]
      refine ⟨(hw n le_rfl).2.im,?_⟩
      change L*σ < depth a (Z (n+1))
      change depth a z - depth a (Z (n+1)) ≤ _ at hq
      linarith [hz.2]

theorem disk_test (h : Shape a σ) (hz : z.im < 0) (hl : L*σ < 1) :
    z ∈ region a σ L ↔ ‖z-a‖^2 < (1-L*σ)^2 * ‖z-conj a‖^2 := by
  have hn := h.pos.trans_le (sep h hz)
  have he : 0 < 1-L*σ := by linarith
  rw [← mul_pow, sq_lt_sq₀ (norm_nonneg _) (by positivity),← div_lt_iff₀ hn]
  simp only [region,mem_ofPred_eq,hz,true_and,depth,disk,norm_div]
  constructor <;> intro hi <;> linarith

theorem interpolate (z w a : ℂ) {u v : ℝ} (he : u+v=1) :
    ‖u • z + v • w - a‖^2 =
      u*‖z-a‖^2 + v*‖w-a‖^2 - u*v*‖z-w‖^2 := by
  rw [show v=1-u by linarith]
  simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,
    add_re,add_im,smul_re,smul_im,smul_eq_mul]
  ring

theorem convex (h : Shape a σ) (hl : 0 < L) :
    Convex ℝ (region a σ L) := by
  intro z hz w hw u v hu hv he
  have hs : L*σ < 1 := by
    have := hz.2
    unfold depth at this
    linarith [norm_nonneg (disk a z)]
  have hi : (u • z+v • w).im < 0 := by
    simp only [add_im,smul_im,smul_eq_mul]
    rcases hu.eq_or_lt with hh | hh
    · rw [← hh,show v=1 by linarith,zero_mul,zero_add,one_mul]; exact hw.1
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hh hz.1)
      (mul_nonpos_of_nonneg_of_nonpos hv hw.1.le)
  rw [disk_test h hi hs,interpolate _ _ _ he,interpolate _ _ _ he]
  have h₁ := (disk_test h hz.1 hs).mp hz
  have h₂ := (disk_test h hw.1 hs).mp hw
  have h₃ : (1-L*σ)^2 ≤ 1 := by nlinarith [mul_pos hl h.pos]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ u*v*‖z-w‖^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₁.le hu
  have h₆ := mul_le_mul_of_nonneg_left h₂.le hv
  rcases hu.eq_or_lt with hh|hh
  · linarith [mul_lt_mul_of_pos_left h₂ (show 0 < v by linarith)]
  linarith [mul_lt_mul_of_pos_left h₁ hh]

end LeanLibrary.QuadrantDisks
