module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Charts

/-! ReturnAltitude — Separation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem inward_avoids (hw : WakeData ξ η k c) (hc : c ∉ interior mandelbrotSet)
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ P (ball 0 (targetR r)))
    (hi : Inward r P) (h₀ : param (P 0) ∉ closedWake ξ η c)
    (hz : z ∈ ball (0:ℂ) (targetR r)) (hd : Deep r z) :
    param (P z) ∉ closedWake ξ η c := by
  let f : ℝ → ℂ := fun t => param (P (t*z))
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*z ∈ ball 0 (targetR r) := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt f t :=
    (param_analytic _).continuousAt.comp
      ((ha _ (hs t ht)).continuousAt.comp (f := fun s : ℝ => (s:ℂ)*z) (continuous_ofReal.mul continuous_const).continuousAt)
  let A := f '' Ioc (0:ℝ) 1
  have hp : IsPreconnected A :=
    isPreconnected_Ioc.image _ (fun t ht => (he t (Ioc_subset_Icc_self ht)).continuousWithinAt)
  have hu : A ⊆ interior mandelbrotSet := by
    rintro _ ⟨t,ht,rfl⟩
    exact hi _ (hs t (Ioc_subset_Icc_self ht)) (deep_segment hr hd ht)
  have hn : c ∉ A := fun h => hc (hu h)
  have hm : param (P z) ∈ A := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  rw [wake_formula hw]
  intro hx
  have hv := (mem_insert_iff.mp hx).resolve_left (show param (P z) ≠ c from fun h => hn (h ▸ hm))
  have hy := connected_side (wake_open hw) (root_in_plane hw) hp (hu.trans interior_subset)
    hn ⟨_,hm,hv.2⟩
  have hf : f 0 ∈ closure A := mem_closure_image (he _ (left_mem_Icc.mpr zero_le_one))
    (by rw [closure_Ioc zero_ne_one];exact left_mem_Icc.mpr zero_le_one)
  have ht : A ⊆ closedWake ξ η c :=
    fun a h => ⟨interior_subset (hu h),subset_closure (hy h)⟩
  apply h₀
  simpa only [f,ofReal_zero,zero_mul] using
    (closure_minimal ht (closed_wake_continuum hw).1.isClosed hf)

theorem strip (hw : WakeData ξ η k c) (hc : c ∉ interior mandelbrotSet)
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ P (ball 0 (targetR r)))
    (hi : Inward r P) (h₀ : param (P 0) ∉ closedWake ξ η c)
    (hz : z ∈ ball (0:ℂ) (targetR r)) (he : param (P z) ∈ closedWake ξ η c) :
    z⁻¹.im ≤ lossR r := by
  have hn : z ≠ 0 := by rintro rfl;exact h₀ he
  exact le_of_not_gt fun h => inward_avoids hw hc hr ha hi h₀ hz ((deep_iff hn).mpr h) he

end LeanLibrary.ReturnAltitude
