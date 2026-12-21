module

public import LeanLibrary.ComplexDynamics.Tuning.LogPacking

/-! A uniform bound on the total logarithmic displacement of separated rays. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}


theorem rayStepBound_nonneg (D : ℝ) : 0 ≤ rayStepBound D :=
  mul_nonneg (omit_nonneg _) (norm_nonneg _)

def raySample (B : ℂ → ℂ) (D t : ℝ) (u : ℂ) (i : ℕ) :=
  rayLog B u (rayDepth D t i)

theorem sample_step (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1) (i : ℕ) :
    ‖raySample B D t u (i+1) - raySample B D t u i‖ ≤ rayStepBound D := by
  have hh := rayLog_step h hb hu hd (rayDepth_pos hd ht (i+1)) (rayDepth_small hd ht hs _)
  rw [rayDepth_step hd,norm_sub_rev] at hh
  exact hh

private theorem sample_overlap (h : ExteriorChart c g) (hb : diskLog g x B)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1)
    (he : (i+1)%4 = (j+1)%4)
    (hl : ε ≤ ‖raySample B D t u (i+1) - raySample B D t u i‖)
    (hw : Complex.exp w = Complex.exp (raySample B D t v (j+1)))
    (hw' : ‖w - raySample B D t u (i+1)‖ < ε/(probeCost D + 1)) :
    i = j ∧ dist u v < 8*t*D := by
  have hi := rayDepth_pos hd ht (i+1)
  have hj := rayDepth_pos hd ht (j+1)
  have his := rayDepth_small hd ht hs (i+1)
  have hjs := rayDepth_small hd ht hs (j+1)
  have hex : w ∈ logProbe B u D (rayDepth D t (i+1)) '' unitBall := by
    by_contra hn
    have hh := rayLog_omission h hb hu hd hi his hn
    rw [rayDepth_step hd,norm_sub_rev] at hh
    have hc : 0 ≤ probeCost D := omit_nonneg _
    have hl' := hl.trans hh
    have hh' := (lt_div_iff₀ (by linarith : 0 < probeCost D + 1)).mp hw'
    unfold raySample at hh'
    nlinarith [norm_nonneg (w - rayLog B u (rayDepth D t (i+1)))]
  obtain ⟨z,hz,rfl⟩ := hex
  have hz' : (0:ℂ) ∈ unitBall := mem_ball_self one_pos
  unfold raySample at hw
  rw [← (logProbe_values B v hd _).1,exp_logProbe hb hu hd hi hz,
    exp_logProbe hb hv hd hj hz',sub_left_inj] at hw
  have hq := h.bijective.injOn (probe_depth hu hd hi hz).1 (probe_depth hv hd hj hz').1 hw
  refine ⟨Nat.succ.inj (probe_index hd ht hu hv he hz hz' hq),?_⟩
  have ha := probe_chord hu hd hi his hz
  have ha' := probe_chord hv hd hj hjs hz'
  rw [hq] at ha
  have hle (l : ℕ) : rayDepth D t l * (2*D) ≤ t*(2*D) :=
    mul_le_mul_of_nonneg_right (by simpa [rayDepth] using rayDepth_le hd ht (Nat.zero_le l))
      (by linarith)
  apply (dist_triangle_left _ _ (probeArg v D (rayDepth D t (j+1)) 0)).trans_lt
  linarith [hle (i+1),hle (j+1)]

private theorem sum_steps {α : Type} [Fintype α] {q : α → ℝ} {C : ℝ}
    (hε : 0 < ε) (hq : ∀ i, q i ≤ C) :
    ∑ i, q i ≤ Fintype.card α * ε +
      ((Finset.univ.filter fun i => ε ≤ q i).card:ℝ) * C := by
  calc
    _ ≤ ∑ i, (ε + if ε ≤ q i then C else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split <;> linarith [hq i]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp

/-- For arbitrary numbers of rays and scales, the cost of steps larger than
ε is bounded by the real width alone. No landing assumption is needed. -/
theorem ray_packing (hd : 2 ≤ D) (hε : 0 < ε) :
    ∃ P : ℝ, 0 < P ∧ ∀ {g B : ℂ → ℂ} {c x : ℂ} {t M : ℝ} {N n : ℕ},
      ExteriorChart c g → diskLog g x B → 0 < t → t*(2*D) < 1 → 0 ≤ M →
      ∀ u : Fin N → ℂ, (∀ a, ‖u a‖ = 1) → (∀ a b, a ≠ b → 8*t*D < dist (u a) (u b)) →
      (∀ a i, i ≤ n → |(raySample B D t (u a) i).re| ≤ M) →
      ∑ a, ‖raySample B D t (u a) n - raySample B D t (u a) 0‖ ≤
        (N:ℝ)*n*ε + P*(2*M+1) := by
  have hc : 0 ≤ probeCost D := omit_nonneg _
  have hb' := rayStepBound_nonneg D
  obtain ⟨P,hP,hpack⟩ := cylinder_packing (div_pos hε (by linarith : 0 < probeCost D+1))
  refine ⟨P*rayStepBound D + 1,by positivity,?_⟩
  intro g B c x t M N n h hb ht hs hM u hu hsep hL
  let L (a : Fin N) := raySample B D t (u a)
  let q (p : Fin N × Fin n) := ‖L p.1 (p.2.val+1) - L p.1 p.2.val‖
  let S := Finset.univ.filter fun p => ε ≤ q p
  let center (p : S) := L p.val.1 (p.val.2.val+1)
  let color (p : S) : Fin 4 := ⟨(p.val.2.val+1)%4,Nat.mod_lt _ (by decide)⟩
  have hcard : (S.card:ℝ) ≤ P*(2*M+1) := by
    rw [← Fintype.card_coe]
    apply hpack center color M hM (fun p => hL _ _ p.val.2.isLt)
    intro a b he w hw hw'
    obtain ⟨heq,hdist⟩ := sample_overlap (i := a.val.2.val) (j := b.val.2.val)
      h hb (hu a.val.1) (hu b.val.1) hd ht hs (congrArg Fin.val he)
      (Finset.mem_filter.mp a.property).2 hw hw'
    exact Subtype.ext (Prod.ext (by_contra fun hn => (hsep _ _ hn).not_ge hdist.le)
      (Fin.ext heq))
  have hsum := sum_steps (q := q) hε (fun p => sample_step h hb (hu p.1) hd ht hs p.2.val)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hsum
  calc
    _ ≤ ∑ p, q p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => ?_
      change ‖L a n - L a 0‖ ≤ ∑ j : Fin n, ‖L a (j.val+1) - L a j.val‖
      rw [Fin.sum_univ_eq_sum_range (fun j => ‖L a (j+1) - L a j‖),
        ← Finset.sum_range_sub (L a)]
      exact norm_sum_le _ _
    _ ≤ _ := hsum.trans (add_le_add le_rfl (by
      nlinarith [mul_le_mul_of_nonneg_right hcard hb']))

end LeanLibrary.Tuning
