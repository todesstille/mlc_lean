module

public import LeanLibrary.ComplexDynamics.InnerMultiplier.Relative

/-! InnerMultiplier — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InnerMultiplier

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.SatelliteSector
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.RotationTree LeanLibrary.SchlichtReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem lift_regular (e : Section f D) (h : Extends p a H) (hi : region p a ⊆ D) :
    AnalyticOnNhd ℂ (f ∘ H) disk ∧ InjOn (f ∘ H) disk := by
  have hh (u) (hu : u ∈ disk) := e.inverse _ (hi (h.inside.backward hu))
  constructor
  · intro u hu
    have ha := param_analytic (f (H u))
    have hd := param_ne (show param (f (H u)) ≠ 1/4 by
      rw [hh _ hu];exact (e.domain (hi (h.inside.backward hu))).2)
    have hc := (e.continuous _ (hi (h.inside.backward hu))).comp
      (h.inside.inverse _ hu).continuousAt
    have hg := ha.analyticAt_localInverse hd
    rw [hh _ hu] at hg
    apply (hg.comp (h.inside.inverse _ hu)).congr
    filter_upwards [isOpen_ball.mem_nhds (show u ∈ ball (0:ℂ) 1 from hu),
      hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)] with v hv hv'
    simp only [comp_apply] at hv' ⊢
    rwa [hh _ hv] at hv'
  intro u hu v hv he
  have h₀ := congrArg param he
  rw [comp_apply,comp_apply,hh _ hu,hh _ hv] at h₀
  exact h.inside.right.injOn hu hv h₀

theorem lift_bounds (e : Section f D) (h : Extends p a H) (hi : region p a ⊆ D)
    (hx : param x = H 1) (hu : u ∈ disk) (hw : w ∈ disk) :
    ‖f (H w)-x‖ ≤ loss w * (loss u * ‖f (H u)-x‖) := by
  obtain ⟨ha,hj⟩ := lift_regular e h hi
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha _ hz)).mp
    ⟨_,isOpen_ball.mem_nhds hz,hj⟩
  apply two_points ha hj hd _ hu hw
  intro z hz' he
  have ht : H 1 ∈ frontier (region p a) := by
    rw [← h.circle]
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr norm_one)
  rw [h.inside.domain.frontier_eq] at ht
  apply ht.2
  rw [← hx,← he,comp_apply,e.inverse _ (hi (h.inside.backward hz'))]
  exact h.inside.backward hz'

theorem containing_sheet (hp : 0 < p) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den V θ (D,param x)) :
    ∃ S f, Section f S ∧ f (param x) = x ∧ D ⊆ S ∧ param x ∈ S := by
  obtain ⟨m,y,ξ,η,g,_,e⟩ := sector_of_step hp hq (angle_order θ) hs
  obtain ⟨b,_,hb⟩ := (component_iff (locus_eq _)).mp hs.1
  change D = _ at hb
  have hm : D ⊆ mandelbrotSet := by
    rw [hb]
    exact (connectedComponentIn_subset _ _).trans ((locus_interior _).trans interior_subset)
  have he := wake_outside e.wake (not_cusp hp hq hs.2)
  have hc := (closed_wake_continuum e.wake).1
  have hv : param x ∈ closedWake ξ η (param x) := by
    rw [wake_formula e.wake];exact mem_insert _ _
  obtain ⟨f,hf,hx⟩ := section_exists hv he hc
  exact ⟨_,f,hf,hx,fun _ hz => ⟨hm hz,subset_closure (e.child hz)⟩,hv⟩

end LeanLibrary.InnerMultiplier
