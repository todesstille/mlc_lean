module

public import LeanLibrary.ComplexDynamics.ReturnRecognition.Identity

/-! Boundary identification and derivative transport at a rational attachment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnRecognition

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem real_germ (h₁ : AnalyticAt ℂ f u) (h₂ : AnalyticAt ℂ g u)
    (hu : u ∈ ball (0:ℂ) r) (hi : u.im = 0)
    (h : EqOn f g (upper r)) : f =ᶠ[𝓝 u] g := by
  apply (h₁.frequently_eq_iff_eventually_eq h₂).mp
  have ht : Tendsto (fun t : ℝ => u + (t:ℂ)) (𝓝[≠] 0) (𝓝 u) := by
    have hh : ContinuousAt (fun t : ℝ => u + (t:ℂ)) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have hn : Tendsto (fun t : ℝ => u + (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simpa using ht'
  apply hn.frequently
  apply Eventually.frequently
  filter_upwards [ht.eventually (isOpen_ball.eventually_mem hu)] with t ht'
  exact h ⟨ht',by simp [hi]⟩

theorem turn_deriv (u : ℂ) : HasDerivAt turn (turn u * kappa) u := by
  have h := (hasDerivAt_exp (kappa*u)).comp u ((hasDerivAt_id' u).const_mul kappa)
  rw [mul_one] at h
  exact h

theorem boundary_data (e : Extends p a H) (hp : AnalyticOnNhd ℂ P (ball 0 r))
    (hu : u ∈ ball (0:ℂ) r) (hi : u.im = 0)
    (h : EqOn (param ∘ P) (H ∘ turn) (upper r)) :
    param (P u) = H (turn u) ∧
    HasDerivAt (param ∘ P) (deriv H (turn u)*(turn u*kappa)) u := by
  have hh := e.analytic _ (closed_upper hi.ge)
  have he := real_germ ((param_analytic _).comp (hp _ hu)) (hh.comp (turn_jet.1 _ (mem_univ _))) hu hi h
  exact ⟨he.self_of_nhds,(hh.differentiableAt.hasDerivAt.comp u
    (turn_deriv u)).congr_of_eventuallyEq he⟩

theorem satellite_regular (hp : 0 < p) (hq : 1 < q) (e : Extends p a H)
    (e' : Extends (p*q) a₀ J) (hr : IsPrimitiveRoot w q) (he : J 1 = H w) :
    deriv J 1 ≠ 0 := by
  obtain ⟨hw,hn⟩ := SatelliteAttachment.unit_root hq hr
  obtain ⟨_,_,_,hs⟩ := e.boundary w hw
  have hne : deriv H w ≠ 0 := by
    rcases hs with h|h
    · exact h.2.1 hn
    exact (hn h.1).elim
  have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  intro h
  have heq := derivative_ratio hp hq e e' hr he
  rw [h,mul_zero] at heq
  exact (neg_ne_zero.mpr (mul_ne_zero hw' hne)) heq.symm

end LeanLibrary.ReturnRecognition
