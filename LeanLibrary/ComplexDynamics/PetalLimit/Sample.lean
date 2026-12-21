module

public import LeanLibrary.ComplexDynamics.CompactReentry.Result

/-! Convergence on the postcritical samples of the marked chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalLimit

open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- Interior comparison uses neither a boundary convergence hypothesis
nor a particular normalization algorithm for the perturbed charts. -/
structure Samples (f : ℂ → ℂ) (S : Set ℂ) (Z : ℂ → ℂ)
    (G U : ℕ → ℂ → ℂ) (B : ℕ → ℝ) : Prop where
  based : Based f S
  model : Reference f Z
  grows : Tendsto B atTop atTop
  maps : ∀ z ∈ S, Joint G z (f z)
  analytic : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (U n) (band (B n))
  mark : ∀ᶠ n in atTop, U n 1 = criticalValue
  abel : ∀ᶠ n in atTop, ∀ w ∈ band (B n), w+1 ∈ band (B n) → G n (U n w) = U n (w+1)
  small : ∀ᶠ n in atTop, ∀ w ∈ band (B n), ‖U n w‖ ≤ 1

variable (d : Samples f S Z G U B)

include d in
theorem grows {w : ℂ} (hw : w ∈ target) : ∀ᶠ n in atTop, w ∈ band (B n) :=
  (d.grows.eventually (eventually_ge_atTop w.re)).mono fun _ hn => ⟨hw,hn⟩

include d in
theorem sample (k : ℕ) :
    Tendsto (fun n => U n (1+k)) atTop (𝓝 (Z (1+k))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,d.model.marked]
    exact tendsto_const_nhds.congr' (d.mark.mono fun _ hn => hn.symm)
  | succ k ih =>
    have hw := nat_target LeanLibrary.AttractingSector.one_mem k
    have hu : Z (1+k) ∈ S :=
      d.based.contains (mem_ball_zero_iff.mpr (by linarith [(d.model.small _ hw).2]))
    have hl := (d.maps _ hu).eval tendsto_id ih
    rw [d.model.add _ hw] at hl
    have ht : 1+(k:ℂ)+1 ∈ target := by simpa using nat_target hw 1
    simp only [Nat.cast_succ,← add_assoc]
    refine hl.congr' ?_
    filter_upwards [d.abel,grows d hw,grows d ht] with n he hn hc using he _ hn hc

include d in
theorem uniform_compact (hk : IsCompact K) (hi : K ⊆ right) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ K, ‖U n (1+w) - Z (1+w)‖ < ε := by
  obtain ⟨m,h⟩ := finite_test hk hi 2 he
  have hc : ∀ᶠ n in atTop, ∀ k ∈ Set.Iic m,
      ‖U n (1+((k+2:ℕ):ℂ)) - Z (1+((k+2:ℕ):ℂ))‖ ≤ 1 / ((m:ℝ)+1) := by
    rw [eventually_all_finite (finite_Iic m)]
    intro k _
    exact (Metric.tendsto_nhds.mp (sample d (k+2)) (1/((m:ℝ)+1)) (by positivity)).mono
      (fun n hn => by simpa only [dist_eq_norm] using hn.le)
  filter_upwards [hc,d.analytic,d.small,d.grows.eventually (eventually_ge_atTop ((m:ℝ)+4))]
    with n hn ha hb ht
  have hw {w : ℂ} (hh : w ∈ slab (m+2)) : 1+w ∈ band (B n) := by
    have hu := hh.2
    push_cast at hu
    change 1 ≤ (1+w).re ∧ (1+w).re ≤ _
    rw [add_re,one_re];constructor <;> linarith [hh.1]
  apply h (fun w => U n (1+w)-Z (1+w))
  · intro w hz
    exact ((ha _ (hw hz)).sub (d.model.analytic _ (hw hz).1)).comp
      (f := fun z => 1+z) (analyticAt_const.add analyticAt_id)
  · intro w hz
    exact (norm_sub_le _ _).trans (by linarith [hb _ (hw hz),(d.model.small _ (hw hz).1).2])
  · intro k hk
    simpa using hn k hk

end LeanLibrary.PetalLimit
