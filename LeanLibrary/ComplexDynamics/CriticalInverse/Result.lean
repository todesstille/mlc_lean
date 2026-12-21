module

public import LeanLibrary.ComplexDynamics.CriticalInverse.Principal

/-! The quadratic model has the same critical inverse data on the same slit disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalInverse

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {S : Set ℂ} {G : ℂ → ℂ}

def quadratic (y : ℂ) := (8/27)*(Complex.sqrt (1+(27/4)*y) - 1)

theorem quadratic_right (y : ℂ) : Qzero (quadratic y) = y := by
  unfold Qzero quadratic
  linear_combination (4/27:ℂ) * Complex.sq_sqrt (1+(27/4)*y)

theorem quadratic_slit (hy : y ∈ cut) : 1 + (27/4)*y ∈ slitPlane := by
  rw [cut,mem_ofPred_eq,mem_slitPlane_iff] at hy
  rw [mem_slitPlane_iff]
  norm_num [criticalValue] at hy ⊢
  rcases hy with he|he
  · left;linarith
  · right;assumption

theorem principal_quadratic : Principal Qzero univ quadratic := by
  have hd (z : ℂ) : deriv Qzero z = 1 + (27/8)*z := by
    change deriv (fun w : ℂ => w + (27/16)*w^2) z = _
    rw [deriv_fun_add differentiableAt_id ((differentiableAt_id.pow 2).const_mul _),
      deriv_id'',deriv_const_mul_field,((hasDerivAt_id' z).fun_pow 2).deriv]
    ring
  have h0 : 1 + (27/4)*criticalValue = 0 := by unfold criticalValue;ring
  refine ⟨Or.inl ⟨rfl,rfl⟩,?_,fun _ _ => mem_univ _,fun _ _ => quadratic_right _,
    by simp [quadratic],?_,mem_univ _,quadratic_right _,?_,?_⟩
  · intro y hy
    have hg := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (quadratic_slit hy.1)
    have ha : AnalyticAt ℂ (fun z => 1+(27/4)*z) y :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact analyticAt_const.mul ((hg.comp (f := fun z : ℂ => 1+(27/4)*z) ha).sub analyticAt_const)
  · have hc : ContinuousAt (fun z : ℂ => 1+(27/4)*z) criticalValue := by fun_prop
    have hs : ContinuousAt Complex.sqrt (1+(27/4)*criticalValue) :=
      continuousAt_sqrt (Or.inl (by rw [h0,zero_re]))
    exact (continuousAt_const.mul ((hs.comp (f := fun z : ℂ => 1+(27/4)*z) hc).sub continuousAt_const)).continuousWithinAt
  · rw [hd,quadratic,h0,Complex.sqrt_zero];ring
  · rw [funext hd,deriv_const_add,deriv_const_mul_field,deriv_id'',mul_one]
    norm_num

theorem principal_exists (hf : Based f S) : ∃ G, Principal f S G := by
  rcases hf with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact ⟨_,principal_quadratic⟩
  · exact ⟨_,principal_cubic hφ⟩

theorem Principal.regular (h : Principal f S G) (hy : y ∈ window) : deriv G y ≠ 0 := by
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.analytic _ hy)).mp
  refine ⟨window,window_open.mem_nhds hy,?_⟩
  intro u hu v hv he
  rw [← h.right u hu,← h.right v hv,he]

theorem Principal.local_left (h : Principal f S G) :
    ∀ᶠ z in 𝓝 (0:ℂ), G (f z) = z := by
  have hx := (base_data h.based.base)
  have hc := (hx.analytic _ (mem_ball_self (by norm_num : (0:ℝ) < 1/2))).continuousAt
  have hg : ContinuousAt G (f 0) := by rw [hx.zero];exact (h.analytic _ zero_window).continuousAt
  have h0 : G (f 0) = 0 := by rw [hx.zero,h.origin]
  have hi := (base_disk h.based.base).injective
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<3/20),
    (hg.comp hc).preimage_mem_nhds (ball_mem_nhds _ (by norm_num : (0:ℝ)<3/20)),
    hc.preimage_mem_nhds (window_open.mem_nhds (by rw [hx.zero];exact zero_window))] with z hz ht hu
  change G (f z) ∈ ball (G (f 0)) (3/20) at ht
  rw [h0] at ht
  exact hi ht hz (h.right _ hu)

end LeanLibrary.CriticalInverse
