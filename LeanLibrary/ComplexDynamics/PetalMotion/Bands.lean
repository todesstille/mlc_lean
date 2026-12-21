module

public import LeanLibrary.ComplexDynamics.PetalMotion.Inverse

/-! A common normalized chart on any admissible fixed band in a holomorphic family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalMotion

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.PetalExtension LeanLibrary.MovingMark
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S T : Set ℂ} {H L E K : ℂ → ℂ → ℂ} {A v₀ : ℂ → ℂ} {p q : ℂ}
variable {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {D₀ r₀ R₀ η : ℝ} {m : ℂ → ℂ} {τ : ℂ → ℂ → ℂ}

theorem moving_transport (h : Base H S) (hl : ∀ p ∈ S, Label (H p) (L p))
    (hm : Moving H A S D₀ r₀ R₀ η ρ D R N)
    (hy : ∀ p ∈ S, Mark (H p) (A p) (coordinates H A R N p) N J (m p))
    (ht : ∀ p ∈ S, Transport (H p) (L p) (A p) (m p)
      (coordinates H A R N p) (E p) N (J+1) B ε) (hw : w ∈ band B) :
    AnalyticOnNhd ℂ (fun p => E p w) S := by
  have hc := hm.translated hy (fun p hp => (ht p hp).inside _ hw)
  refine h.tracked_inverse (n := J+1) hm.angle (fun _ hp => (ht _ hp).angle) hl hw.1
    (fun p hp => follows ((ht p hp).tracks _ hw) (ht p hp).accuracy) ?_
  intro p hp
  apply (hc p hp).congr
  filter_upwards [h.domain.mem_nhds hp] with q hq
  exact ((ht q hq).image _ hw).symm

def Positive (a : ℂ) (r : ℝ) := a ∈ ball (0:ℂ) r ∧ a ≠ 0 ∧ |a.im| ≤ a.re

theorem moving_bands :
    ∃ C > 0, ∃ r > 0, ∀ {H S A B}, Base H S → AnalyticOnNhd ℂ A S → 3 ≤ B →
      (∀ p ∈ S, Positive (A p) r ∧ B+C ≤ (A p)⁻¹.re) →
      ∃ E : ℂ → ℂ → ℂ, (∀ p ∈ S, Clear (H p) (A p) B (E p)) ∧
        ∀ w ∈ band B, AnalyticOnNhd ℂ (fun p => E p w) S := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨J,M,C,hC,r,hr,hr',hu⟩ := uniform_transport q allowance_pos le_rfl
  obtain ⟨s,hs,_,hg⟩ := q.radius 1
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp
    (CriticalInverse.window_open.mem_nhds zero_window)
  let c := C + reserve R D
  refine ⟨c+J+M+1,by unfold c;have := reserve_pos R D;positivity,
    min r (min s (d/60)),by positivity,?_⟩
  intro H S A B h ha hB hp
  let N := ⌈B⌉₊+J+M
  have hn : M ≤ N := by unfold N;omega
  have hb : B ≤ N+1-(J:ℝ) := by
    unfold N;push_cast;linarith [Nat.le_ceil B,Nat.cast_nonneg (α := ℝ) M]
  have hw (p) (ht : p ∈ S) : (N:ℝ)+c ≤ (A p)⁻¹.re := by
    unfold N;push_cast;linarith [(hp p ht).2,Nat.ceil_lt_add_one (by linarith : 0 ≤ B)]
  have he (p) (ht : p ∈ S) : A p ∈ ball (0:ℂ) r ∧ A p ∈ ball (0:ℂ) s ∧ ‖A p‖ < d/60 := by
    simpa only [mem_ball,dist_zero_right,lt_min_iff] using (hp p ht).1.1
  have ht (p) (h₁ : p ∈ S) := hg (A p) (he p h₁).2.1 (hp p h₁).1.2.1 (hp p h₁).1.2.2
  have hm : Moving H A S D₀ r₀ R₀ η (1/32) D R N :=
    ⟨q,h.domain,ha,h.joint,h.base,fun _ hh => ball_subset_ball hr' (he _ hh).1,
      fun _ hh => (ht _ hh).1,fun _ hh => (ht _ hh).2.1,fun p hh => by
        have hh' := hw p hh
        unfold c at hh';linarith⟩
  choose! L hl using fun p (hh : p ∈ S) => labels (h.base p hh)
  have hc (p) (hh : p ∈ S) := hu (h.base p hh) (he p hh).1
    (hp p hh).1.2.1 (hp p hh).1.2.2 hn (by
      have hh' := hw p hh
      unfold c at hh';linarith [reserve_pos R D]) (by linarith : 1 ≤ B) hb
  choose! m hy hz using fun p (hh : p ∈ S) => (hc p hh).2.2
  choose! E hE hU using fun p (hh : p ∈ S) => hz p hh (L p) (hl p hh).toReference
  refine ⟨E,?_,fun _ hw' => moving_transport h hl hm hy hE hw'⟩
  intro p hh
  have hx := hE p hh
  have hs' := q.start (h.base p hh) (hm.range hh) (hm.sectorial p hh) (hm.room p hh)
  have hs'' : fixedPt (H p) (A p) ∈ CriticalInverse.window :=
    hd' (mem_ball_zero_iff.mpr (by linarith [hs'.control.input.upper,(he p hh).2.2]))
  obtain ⟨g,j,hg,hj,heq⟩ := (hl p hh).shape
  apply clear_of_comparison (h.base p hh) hg hj hB (hU p hh) hx.angle hs''
  rw [← heq]
  exact fun _ hw' => hx.close hw'

end LeanLibrary.PetalMotion
