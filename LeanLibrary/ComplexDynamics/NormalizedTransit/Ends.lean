module

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Transport

/-! Preserving the upper and lower limits under a finite pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizedTransit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem end_follows (h : Reference f Z) (hw : w ∈ target)
    (hx : twist f b x = x) (hb : ‖x‖ < allowance/2) (ht : 6/allowance ≤ |w.im|) :
    Follows f Z b n w x := by
  intro i _
  rw [iterate_fixed hx]
  have hZ := (h.ends _ (nat_target hw i)).2
  have hn := abs_im_le_norm (w+(i:ℂ))
  rw [add_im,natCast_im,add_zero] at hn
  have hl := (div_le_iff₀ allowance_pos).mp (ht.trans hn)
  have he : ‖Z (w+i)‖ < allowance/2 := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (w+(i:ℂ))),norm_nonneg (Z (w+i))]
  exact (norm_sub_le _ _).trans_lt (by linarith)

variable {l : Filter ℂ} (d : Transport f Z a t Y U N n B ε)

include d in
theorem Transport.limit (hs : ∀ᶠ w in l, w ∈ band B) (hx : twist f (turn a) x = x)
    (hb : ‖x‖ < allowance/2) (ht : ∀ᶠ w in l, 6/allowance ≤ |w.im|)
    (hy : Tendsto (fun w => Y (t+w)) l (𝓝 x)) : Tendsto U l (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hs,ht,Metric.tendsto_nhds.mp hy (δ/50^n) (by positivity)] with w hw hh he
  rw [dist_eq_norm] at he ⊢
  have hl := trace_bound d.base d.model d.angle hw.1 (follows (d.tracks w hw) d.accuracy)
    (end_follows d.model hw.1 hx hb hh)
  rw [d.image _ hw,iterate_fixed hx] at hl
  exact hl.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp he))

include d in
theorem Transport.ends (p : Input f a) (q : Long f a D N X Y)
    (hb : ‖fixedPt f a‖ < allowance/2) (hs : ∀ᶠ w in l, w ∈ band B) :
    (Tendsto im l atTop → Tendsto U l (𝓝 0)) ∧
    (Tendsto im l atBot → Tendsto U l (𝓝 (fixedPt f a))) := by
  have hm : ∀ᶠ z in map (fun w : ℂ => t+w) l, z ∈ wide N :=
    eventually_map.mpr (hs.mono fun w hw => d.inside w hw)
  constructor
  · intro hup
    refine d.limit hs (origin_fixed p.base _).1 (by rw [norm_zero];exact half_pos allowance_pos)
      ((hup.eventually (eventually_ge_atTop _)).mono fun _ he => he.trans (le_abs_self _)) ?_
    apply (q.ends hm).1
    rw [tendsto_map'_iff]
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [hup.eventually (eventually_ge_atTop (c-t.im))] with w hw
    simp only [comp_apply,add_im]
    linarith
  · intro hdown
    refine d.limit hs (second_fixed p) hb ?_ ?_
    · filter_upwards [hdown.eventually (eventually_le_atBot (-(6/allowance)))] with w hw
      linarith [neg_le_abs w.im]
    apply (q.ends hm).2
    rw [tendsto_map'_iff]
    refine tendsto_atBot.mpr fun c => ?_
    filter_upwards [hdown.eventually (eventually_le_atBot (c-t.im))] with w hw
    simp only [comp_apply,add_im]
    linarith

end LeanLibrary.NormalizedTransit
