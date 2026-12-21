module

public import LeanLibrary.ComplexDynamics.AnalyticLanding.Defs

public section

namespace LeanLibrary.AnalyticLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence

theorem fixed_mark {p : ℕ} {c x : ℂ} (hf : IsPeriodicPt (quadraticMap c) p x)
    (hd : deriv ((quadraticMap c)^[p]) x ≠ 1) :
    ∃ A, FixedMark p c x A := by
  -- BEGIN PROOF
  have hfix : LeanLibrary.QuadraticContact.family c p 0 x = x := by
    simpa only [LeanLibrary.QuadraticContact.family, add_zero] using hf.eq
  have hne : deriv (LeanLibrary.QuadraticContact.family c p 0) x ≠ 1 := by
    simpa only [LeanLibrary.QuadraticContact.family, add_zero] using hd
  obtain ⟨y, hy, huniq⟩ :=
    LeanLibrary.Satellite.fixed_branch (LeanLibrary.QuadraticContact.analytic_family c p (0, x)) hfix hne
  have hshift : AnalyticAt ℂ (fun a : ℂ ↦ a - c) c := by fun_prop
  have hlim : Tendsto (fun a : ℂ ↦ a - c) (𝓝 c) (𝓝 0) := by
    simpa only [sub_self] using hshift.continuousAt.tendsto
  let T (w : ℂ × ℂ) : ℂ × ℂ := (w.1 - c, w.2)
  have hT : ContinuousAt T (c, x) :=
    (continuous_fst.sub continuous_const).continuousAt.prodMk continuous_snd.continuousAt
  have hT0 : T (c, x) = (0, x) := by simp [T]
  have hTlim : Tendsto T (𝓝 (c, x)) (𝓝 (0, x)) := by
    simpa only [hT0] using hT.tendsto
  have hcancel (a : ℂ) : c + (a - c) = a := by ring
  refine ⟨fun a ↦ y (a - c), ⟨hy.analytic.fun_comp_of_eq hshift (sub_self c), ?_, ?_, ?_⟩⟩
  · rw [sub_self, hy.value]
  · filter_upwards [hlim.eventually hy.fixed] with a ha
    simpa only [LeanLibrary.QuadraticContact.family, hcancel] using ha
  · filter_upwards [hTlim.eventually huniq] with w hw
    change (LeanLibrary.QuadraticContact.family c p (w.1 - c) w.2 = w.2 ↔ y (w.1 - c) = w.2) at hw
    simpa only [LeanLibrary.QuadraticContact.family, hcancel] using hw.mp
  -- END PROOF

end LeanLibrary.AnalyticLanding
