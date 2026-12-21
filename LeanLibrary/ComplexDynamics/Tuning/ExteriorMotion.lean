module

public import LeanLibrary.ComplexDynamics.Tuning.CriticalItinerary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Analytic motion of the normalized conjugacy at fixed exterior points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.ReturnFilledSet LeanLibrary.MarkedStraightening
open LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.QuadraticContact

variable {α β : ℝ} {w : ℂ} {m n : ℕ} {A W : Set ℂ}
  {Y : ℂ → ℂ → ℂ} {J M : ℂ → ℂ ≃ₜ ℂ}

variable (h : ParameterFamily α β m w S f J M Y g A B W x k R)
  (s : MovingSeam m c S J Y A W)

  (hp : ∀ t ∈ S, Piecewise (Y t) (first (Y t)) (second (Y t)) k ∧ B ⊆ closedBall 0 R)

variable {E : Set ℂ}

include h s hp in
theorem finite_exterior (ho : IsOpen E) (hi : E ⊆ S) (hr : E ⊆ returnLocus α β m w)
    (n : ℕ) {Z : ℂ → ℂ ≃ₜ ℂ} (hz : ∀ t ∈ E, Resolved ((Y t)^[n]) (Z t)) (ha : a ∈ Bᶜ) :
    DifferentiableOn ℂ (fun t => Z t a) E := by
  intro t ht
  have ht' := hi ht
  obtain ⟨U,e⟩ := (h.patches t ht').extension
  obtain ⟨hs,hb⟩ := extension_pass e ((differentiable_quadraticMap _).iterate _)
  have he := stage_structure e.smooth hs (hp _ ht').1.bound n
  apply DifferentiableAt.differentiableWithinAt
  refine finite_motion (F:=fun u => (Y u)^[n])
    (G:=fun u => (quadraticMap u)^[(m+1)*n]) e.outer (smooth_power e.smooth n)
    h.distortion ?_ ?_ (fun _ _ hn => regular_power h s ht' (hp _ ht').1 hn)
    (power_analytic _) ?_ (outer_distinct h ht' n) ?_ ha
  · intro z
    rw [he z,norm_mul]
    exact mul_le_mul_of_nonneg_right (hs.bound (hp _ ht').1.bound n z) (norm_nonneg _)
  · intro z hz
    rw [he z,stage_zero (hb z hz),zero_mul]
  · intro z _ hzero
    have hh := critical_power_trapped h ht' (hr ht) (hp _ ht').1 hzero
    exact ⟨mem_interior_iff_mem_nhds.mpr (mem_of_superset (e.domain.mem_nhds
      (e.encloses (hh 0))) e.contained),inner_power h s ht' hh n⟩
  filter_upwards [ho.mem_nhds ht] with u hu
  exact ⟨(outer_power h (hi hu) n).1.trans (outer_power h ht' n).1.symm,hz u hu⟩

/-- A single principal normalization for all exterior evaluations. -/
def Approximation (g : ℂ → ℂ) (d x : ℂ) (k : ℝ≥0) (R : ℝ)
    (H : ℂ ≃ₜ ℂ) (b : ℂ) (Z : ℕ → ℂ ≃ₜ ℂ) : Prop :=
  Semiconj (fun z => x * H z + b) g (quadraticMap d) ∧
  TendstoLocallyUniformly (fun n => ⇑(Z n)) H atTop ∧
  ∀ n, Resolved (g^[n]) (Z n) ∧ ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p (Z n) u v

include h hp in
theorem approximation (ht : t ∈ S) (hr : t ∈ returnLocus α β m w) :
    ∃ H b Z, Approximation (Y t) (f t) x k R H b Z := by
  obtain ⟨U,e⟩ := (h.patches _ ht).extension
  have hf := (differentiable_quadraticMap t).iterate (m+1)
  obtain ⟨hs,hb⟩ := extension_pass e hf
  obtain ⟨d,Q,hQ,H,b,he,μ,p,u,v,hd,ht',hH,hinv,hzero⟩ :=
    Extension.unrestricted_controlled e hf (hp _ ht).1 h.distortion (hp _ ht).2
  rw [(h.patches _ ht).exactSet] at hQ
  have hd' := hQ.unique (h.patches _ ht).chart.1
  have hc : ∀ z, first (Y t) z = 0 → ∀ i : ℕ, second (Y t) ((Y t)^[i] z) = 0 := by
    intro z hz i
    have ha := e.encloses (critical_trapped h ht hr hz i)
    exact second_zero ((hf _).congr_of_eventuallyEq
      (e.agrees.symm.eventuallyEq_of_mem (e.domain.mem_nhds ha)))
  obtain ⟨Z,hZ,hz⟩ := resolved_stages e.smooth hs (hp _ ht).1 h.distortion
    (fun z hn => hb z (fun h => hn ((hp _ ht).2 h))) hinv hzero hc hd ht' hH
  refine ⟨H,b,Z,?_,hZ,hz⟩
  rw [← hd',← show ⇑Q = fun z => x * H z + b from funext he]
  exact hQ.globalEq

include h s hp in
theorem principal_exterior_motion (ho : IsOpen E) (hi : E ⊆ S) (hr : E ⊆ returnLocus α β m w) :
    ∃ (Q : ℂ → ℂ ≃ₜ ℂ) (l : ℂ → ℂ),
      (∀ t ∈ E, Semiconj (fun z => x * Q t z + l t) (Y t) (quadraticMap (f t))) ∧
      ∀ a ∈ Bᶜ, DifferentiableOn ℂ (fun t => Q t a) E := by
  choose! Q l Z hh using fun t ht => approximation h hp (hi (show t ∈ E from ht)) (hr ht)
  refine ⟨Q,l,fun t ht => (hh t ht).1,?_⟩
  intro a ha
  obtain ⟨p,q,C,hq,hc,hb⟩ := solution_control h.distortion R
  obtain ⟨L,hL⟩ := controlled_bound (R:=R) (p:=p) (B:=C) ‖a‖ hq
  apply analytic_limit (A:=fun n t => Z t n a) (M:=L) ho
  · intro n
    exact finite_exterior h s hp ho hi hr n (Z:=fun t => Z t n)
      (fun t ht => ((hh t ht).2.2 n).1) ha
  · intro n t ht
    obtain ⟨μ,r,u,v,hd,hr',hu⟩ := ((hh t ht).2.2 n).2
    exact mem_closedBall_zero_iff.mp
      (hL (hb hd hr' hu) (mem_closedBall_zero_iff.mpr le_rfl))
  intro t ht
  exact (tendstoLocallyUniformly_iff_forall_isCompact.mp (hh t ht).2.1
    {a} isCompact_singleton).tendsto_at (mem_singleton a)

/-- Recover the translation from the two divided differences on the exterior.
All evaluation points are independent of the parameter. -/
theorem analytic_translation {Q : ℂ → ℂ ≃ₜ ℂ} {l : ℂ → ℂ}
    (hx : x ≠ 0) (hn : a ≠ b)
    (ha : DifferentiableOn ℂ (fun t => Q t a) E)
    (hb : DifferentiableOn ℂ (fun t => Q t b) E)
    (hc : DifferentiableOn ℂ (fun t => Q t (g a)) E)
    (hd : DifferentiableOn ℂ (fun t => Q t (g b)) E)
    (he : ∀ t ∈ E, ∀ z ∈ ({a,b} : Set ℂ),
      x * Q t (g z) + l t = quadraticMap (f t) (x * Q t z + l t)) :
    DifferentiableOn ℂ l E ∧ DifferentiableOn ℂ f E := by
  have hn' (t) (_ : t ∈ E) : Q t a - Q t b ≠ 0 :=
    sub_ne_zero.mpr ((Q t).injective.ne hn)
  have hl : DifferentiableOn ℂ l E := by
    refine ((((hc.sub hd).div (ha.sub hb) hn').sub
      ((ha.add hb).const_mul x)).div_const 2).congr ?_
    intro t ht
    have h₁ := he t ht a (by simp)
    have h₂ := he t ht b (by simp)
    simp only [quadraticMap] at h₁ h₂
    change l t = ((Q t (g a) - Q t (g b)) / (Q t a - Q t b) - x * (Q t a + Q t b))/2
    have hne := hn' t ht
    field_simp
    apply mul_left_cancel₀ hx
    linear_combination h₂ - h₁
  refine ⟨hl,(((hc.const_mul x).add hl).sub (((ha.const_mul x).add hl).pow 2)).congr ?_⟩
  intro t ht
  have he' := he t ht a (by simp)
  change f t = x * Q t (g a) + l t - (x * Q t a + l t)^2
  rw [he',quadraticMap,add_sub_cancel_left]

include h s hp in
/-- Interior holomorphy without any hypothesis on the nature of the
component, its boundary, or the dynamics in its Fatou set. -/
theorem parameter_holomorphic (ho : IsOpen E) (hi : E ⊆ S) (hr : E ⊆ returnLocus α β m w) :
    DifferentiableOn ℂ f E := by
  obtain ⟨Q,l,he,ha⟩ := principal_exterior_motion h s hp ho hi hr
  obtain ⟨a,ha',b,hb',hn⟩ := outer_distinct h s.center 0
  have hg (z) (hz : z ∈ Bᶜ) : g z ∈ Bᶜ :=
    (show Y c z = g z from (outer_power h s.center 1).1 hz) ▸
      (show Y c z ∈ Bᶜ from (outer_power h s.center 1).2 hz)
  refine (analytic_translation (l:=l) (g:=g) h.nonzero (a:=a) (b:=b) hn
    (ha _ ha') (ha _ hb') (ha _ (hg _ ha')) (ha _ (hg _ hb')) ?_).2
  intro t ht z hz
  have hz' : z ∈ Bᶜ := insert_subset ha' (singleton_subset_iff.mpr hb') hz
  rw [← show Y t z = g z from (outer_power h (hi ht) 1).1 hz']
  exact he t ht z

end Variation

end LeanLibrary.Tuning
