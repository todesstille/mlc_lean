module

public import LeanLibrary.ComplexDynamics.PrimaryRotationSize.Model

/-! PrimaryRotationSize — Upper. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryRotationSize

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily


open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalSatelliteChains LeanLibrary.RotationTree LeanLibrary.SatelliteTower
open LeanLibrary.PrimaryCubicUpper LeanLibrary.RotationInverse
variable {x y : ℂ} {V : Set ℂ}

theorem phase_bound (hp : 1 < p) (hV : BoundedLimb (angle p 0) V) (hb : 0 < B)
    (hu : ∀ c ∈ limb p, (p:ℝ)^3 * dist c (plane p 0) ≤ B)
    (hl : ∀ z : ℂ, ‖z‖ ≤ B → 3 * dist z 0 ≤ (p:ℝ)^3 * dist (plane p z) (plane p 0))
    (hx : x ∈ V) : ‖phase p x‖ < B := by
  obtain ⟨hc,hm,hh⟩ := anchored hp hV
  by_contra! h
  have he : B ∈ Icc ‖phase p (angle p 0)‖ ‖phase p x‖ := by
    refine ⟨?_,h⟩
    simpa [phase,angle] using hb.le
  obtain ⟨y,hy,hy'⟩ := hc.intermediate_value (mem_insert _ _) (mem_insert_of_mem _ hx)
    hh.norm he
  change ‖phase p y‖ = B at hy'
  have ht := hl _ hy'.le
  rw [dist_zero_right,hy',plane,back] at ht
  linarith [hu _ (hm hy)]

theorem angle_radius (hp : 2*B < p) (hb : 0 < B) (hx : ‖x‖ < B) :
    dist (angle p x) (angle p 0) ≤ 2*B/(p:ℝ)^2 := by
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : (p:ℝ)/2 < ‖(p:ℂ)-x‖ := by
    have hh := norm_sub_norm_le (p:ℂ) x
    rw [Complex.norm_natCast] at hh
    linarith
  have h₂ : (p:ℂ)-x ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₃ : (p:ℂ)-0 ≠ 0 := by
    rw [← norm_pos_iff,sub_zero,Complex.norm_natCast]
    exact h₀
  rw [dist_eq_norm,angle_diff h₂ h₃,norm_mul,norm_mul,angle,angle,norm_inv,norm_inv,
    sub_zero,sub_zero,Complex.norm_natCast]
  have h₄ : 0 < ‖(p:ℂ)-x‖ := norm_pos_iff.mpr h₂
  calc
    _ ≤ ((p:ℝ)/2)⁻¹*(p:ℝ)⁻¹*B := by gcongr
    _ = _ := by field_simp

theorem upper_base :
    ∃ C > (0:ℝ), ∀ᶠ p : ℕ in atTop, ∀ V, BoundedLimb (angle p 0) V →
      diam V ≤ C/(p:ℝ)^2 := by
  obtain ⟨B,hB,hu⟩ := PrimaryCubicUpper.radius
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,MeridianArc.scale B,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*B))] with p hp hs hp'
  intro V hV
  have hh (x : ℂ) (hx : x ∈ V) : dist x (angle p 0) ≤ 2*B/(p:ℝ)^2 := by
    have he := phase_bound hp hV hB (hu p hp)
      (fun z hz => (hs _ _ hz (by simpa using hB.le)).1) hx
    simpa only [back] using angle_radius hp' hB he
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  apply (dist_triangle_right x y (angle p 0)).trans
  refine (add_le_add (hh x hx) (hh y hy)).trans_eq ?_
  ring

theorem upper :
    ∃ C > (0:ℝ), ∀ p : ℕ, 1 < p → ∀ x, param x = plane p 0 →
      ∀ V, BoundedLimb x V → diam V ≤ C/(p:ℝ)^2 := by
  obtain ⟨K,hK,hh⟩ := BoundedTransfer.transfer
  obtain ⟨C,hC,h⟩ := upper_base
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hk : 0 < K := by linarith
  refine ⟨max (K*C) (5*(N:ℝ)^2),lt_max_of_lt_left (by positivity),?_⟩
  intro p hp x hx V hV
  have h₁ : 0 < p := by omega
  have hw := TruncatedWake.primary hp
  have ht := two hp
  rcases le_total N p with h'|h'
  · obtain ⟨D,hD,_⟩ := (model hp (x := angle p 0) rfl).1
    have he := hh (x := angle p 0) hw ht hD hx hV
    refine he.trans ((mul_le_mul_of_nonneg_left (hN p h' D hD) hk.le).trans ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [← hx] at hw ht
    apply (BoundedTransfer.uniform_diam hw ht hV).trans
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (le_max_right _ _)
    gcongr

end LeanLibrary.PrimaryRotationSize
