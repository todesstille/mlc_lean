module

public import LeanLibrary.ComplexDynamics.NormalizerLimit.Result

public import LeanLibrary.ComplexDynamics.PetalExtension.Result

/-! The simple critical value and the rotating source in both models. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BaseLimit

open LeanLibrary.NormalizerLimit LeanLibrary.PetalExtension
open LeanLibrary.InouShishikura LeanLibrary.SchlichtReciprocal
open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {φ : ℂ → ℂ} {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem normal_open (h : IsNormalizer φ) : IsOpen (φ '' domainV) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨ha,hd⟩ := normal_regular h domain_open hz
  obtain ⟨g,hg,hl,hr,_⟩ := first_near ha hd
  have ht := hg.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  filter_upwards [ht.eventually (domain_open.eventually_mem hz),hr] with w hw he using ⟨_,hw,he⟩

theorem based_open (h : Based f S) : IsOpen S := by
  rcases h with ⟨_,rfl⟩ | ⟨φ,hφ,rfl⟩
  · exact isOpen_univ
  exact normal_open hφ.normal

theorem critical (h : Based f S) (hx : x ∈ S) (hd : deriv f x = 0) :
    f x = criticalValue ∧ deriv (deriv f) x ≠ 0 := by
  rcases h with ⟨rfl,_⟩ | ⟨φ,hφ,rfl⟩
  · have hD (z : ℂ) : deriv Qzero z = 1 + (27/8)*z := by
      change deriv (fun w : ℂ => w + (27/16)*w^2) z = _
      rw [deriv_fun_add differentiableAt_id ((differentiableAt_id.pow 2).const_mul _),
        deriv_id'',deriv_const_mul_field,((hasDerivAt_id' z).fun_pow 2).deriv]
      ring
    rw [hD] at hd
    have hx : x = -8/27 := by linear_combination (8/27)*hd
    rw [hx,funext hD,deriv_const_add,deriv_const_mul_field,deriv_id'',mul_one]
    norm_num [Qzero,criticalValue]
  rw [(only_critical hφ hx).2.mp hd]
  exact ⟨(simple_critical hφ).2.1,(simple_critical hφ).2.2.2⟩

theorem unturn (ha : Tendsto α atTop (𝓝 0)) :
    Moves (fun n _ => (turn (α n))⁻¹) (fun _ => 1) x := by
  have ht := turn_jet.2.2.continuousAt.tendsto.comp ha
  rw [turn_jet.2.1] at ht
  have hu := ht.inv₀ one_ne_zero
  rw [inv_one] at hu
  exact ⟨analyticAt_const,Eventually.of_forall fun _ => analyticAt_const,
    Eventually.of_forall fun _ => hu.comp index_limit⟩

theorem rotate (ha : Tendsto α atTop (𝓝 0)) (hb : Based f S)
    (hm : ∀ z ∈ S, Moves M id z)
    (he : ∀ n z, z ∈ S → M n z ∈ T n ∧ h n (M n z) = f z) :
    Family f S criticalValue (fun n => twist (h n) (turn (α n)))
      (fun n z => (turn (α n))⁻¹ * M n z) (fun n => source (T n) (α n)) := by
  refine ⟨based_open hb,hb.analytic,fun _ hz => critical hb hz,?_,?_⟩
  · intro z hz
    exact ((unturn ha).mul (hm z hz)).source (Eventually.of_forall fun _ => (one_mul _).symm)
  intro n z hz
  change turn (α n) * _ ∈ T n ∧ h n (turn (α n) * _) = _
  rw [mul_inv_cancel_left₀ (by exact Complex.exp_ne_zero _ : turn (α n) ≠ 0)]
  exact he n z hz

end LeanLibrary.BaseLimit
