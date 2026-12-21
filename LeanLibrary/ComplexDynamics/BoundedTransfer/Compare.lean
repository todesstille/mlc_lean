module

public import LeanLibrary.ComplexDynamics.BoundedTransfer.Global

/-! BoundedTransfer — Compare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedTransfer

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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

theorem transfer_local (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x})) (h : BoundedLimb x D)
    (hy : param y = param x) (g : BoundedLimb y V)
    (hr : SmallAngles r) (hd : diam D < r / 80) :
    diam V ≤ 40 * diam D := by
  obtain ⟨s,hs,he⟩ := on_branch hw ht h
  obtain ⟨_,B,hB,hu,_,hb,_⟩ := classify hw ht
  rw [← hu D h] at hb
  rw [← hy] at hw ht hb
  obtain ⟨t,ht',he'⟩ := on_branch hw ht g
  obtain ⟨_,T,hT,hu',_,hv,_⟩ := classify hw ht
  rw [← hu' V g,← hb] at hv
  have ha (u) (hu : u ∈ V) (v) (hv' : v ∈ V) (hd' : dist u v < r) :
      dist u v ≤ 40 * diam D := by
    obtain ⟨z,hz,hz'⟩ := hv.subset (mem_image_of_mem param hu)
    obtain ⟨w,hw',hw''⟩ := hv.subset (mem_image_of_mem param hv')
    rw [dist_eq_norm] at hd' ⊢
    have hz₁ := (he z hz).2.1
    have hw₁ := (he w hw').2.1
    rw [hz'] at hz₁
    rw [hw''] at hw₁
    exact (LimbTransfer.compare hr ht' hs (he' v hv').1 hd' (he' u hu).2.1 (he' v hv').2.1
      hz₁ hw₁).trans (mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm];exact dist_le_diam_of_mem h.1 hz hw') (by norm_num))
  apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg)
  intro u hu v hv'
  apply ha u hu v hv'
  by_contra! hnr
  have hp := hr.pos
  have hh : r/2 ∈ Icc (dist u u) (dist u v) :=
    ⟨by rw [dist_self];linarith,by linarith⟩
  obtain ⟨z,hz,hz'⟩ := (connected_limb g).intermediate_value hu hv'
    (f := dist u) (continuous_const.dist continuous_id).continuousOn hh
  linarith [ha u hu z hz (by linarith)]

/-- One absolute comparison for the diameters at all lifts. -/
theorem transfer : ∃ K : ℝ, 40 ≤ K ∧
    ∀ {ξ η k x y D V}, WakeData ξ η k (param x) →
      AtMostTwo (mandelbrotSet \ {param x}) → BoundedLimb x D →
      param y = param x → BoundedLimb y V → diam V ≤ K * diam D := by
  obtain ⟨r,hr⟩ := angle_radius
  refine ⟨max 40 (400/r),le_max_left _ _,?_⟩
  intro ξ η k x y D V hw ht h hy g
  by_cases hh : diam D < r / 80
  · exact (transfer_local hw ht h hy g hr hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)
  rw [← hy] at hw ht
  apply (uniform_diam hw ht g).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) diam_nonneg)
  rw [div_mul_eq_mul_div,le_div_iff₀ hr.pos]
  linarith

end LeanLibrary.BoundedTransfer
