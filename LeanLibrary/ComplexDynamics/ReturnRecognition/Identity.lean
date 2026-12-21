module

public import LeanLibrary.ComplexDynamics.ReturnRecognition.Radial

/-! Identifying the physical component on the full upper half-disk. -/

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

theorem accumulating (e : Extends p a H) (h : LogDisk P r)
    (he : param (P 0) = H 1)
    (hd : deriv (param ∘ P) 0 = kappa * deriv H 1) (hn : deriv H 1 ≠ 0) :
    ∃ᶠ u in 𝓝[≠] (0:ℂ), param (P u) = H (turn u) := by
  have hj : AnalyticAt ℂ (param ∘ P) 0 := by
    have hu := (turn_jet.1 _ (mem_univ _)).comp (h.analytic _ (mem_ball_self h.pos))
    exact (hu.div_const).sub (hu.pow 2 |>.div_const)
  have hh := e.analytic 1 (by simp [closedDisk])
  obtain ⟨B,hB,hb,ho,ht⟩ := compare hj hh he hd hn
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
  have hx : Tendsto (fun t : ℝ => B t) (𝓝[<] 1) (𝓝 0) := by
    rw [← hB]
    exact hb.continuousAt.tendsto.comp hc
  have hr := radial_bounds hB ht
  have hn' : ∀ᶠ t : ℝ in 𝓝[<] 1, B t ≠ 0 := by
    filter_upwards [hr] with t hh'
    intro ht'
    simpa [ht',turn_jet.2.1] using hh'.2.1
  apply (tendsto_nhdsWithin_iff.mpr ⟨hx,hn'⟩).frequently
  apply Eventually.frequently
  filter_upwards [hx.eventually (isOpen_ball.eventually_mem (mem_ball_self h.pos)),
    hc.eventually ho,hr,hn'] with t hv he' ht' hn''
  change param (P (B t)) = H t at he'
  have hu := h.occurs _ hv hn''
  rw [he'] at hu
  rw [single e ht'.1 hu ht'.2.1 ht'.2.2,he']

def upper (r : ℝ) := ball (0:ℂ) r ∩ {z | 0 ≤ z.im}

theorem upper_convex (r : ℝ) : Convex ℝ (upper r) :=
  (convex_ball _ _).inter (convex_halfSpace_ge imLm.isLinear _)

theorem closed_upper (hu : 0 ≤ u.im) : turn u ∈ closedDisk := by
  rw [closedDisk,mem_closedBall,dist_zero_right,turn,norm_exp,Real.exp_le_one_iff]
  simp [kappa]
  exact mul_nonneg (by positivity) hu

theorem param_analytic (u : ℂ) : AnalyticAt ℂ param u := by
  have ht := turn_jet.1 u (mem_univ _)
  exact (ht.div_const).sub ((ht.pow 2).div_const)

theorem identify (e : Extends p a H) (h : LogDisk P r)
    (he : param (P 0) = H 1)
    (hd : deriv (param ∘ P) 0 = kappa * deriv H 1) (hn : deriv H 1 ≠ 0) :
    EqOn (param ∘ P) (H ∘ turn) (upper r) := by
  have hj : AnalyticOnNhd ℂ (param ∘ P) (upper r) :=
    fun u hu => (param_analytic _).comp (h.analytic u hu.1)
  have hh : AnalyticOnNhd ℂ (H ∘ turn) (upper r) :=
    fun u hu => (e.analytic _ (closed_upper hu.2)).comp (turn_jet.1 _ (mem_univ _))
  exact hj.eqOn_of_preconnected_of_frequently_eq hh (upper_convex _).isPreconnected
    ⟨mem_ball_self h.pos,by simp⟩ (accumulating e h he hd hn)

end LeanLibrary.ReturnRecognition
