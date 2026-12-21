module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Stable

/-! No crossing outside any open disk containing the trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TraceBarrier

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

theorem Faces.product (h : Faces x y) : 0 < (x * conj y).re := by
  rwa [mul_re,conj_re,conj_im,mul_neg,sub_neg_eq_add]

theorem Barrier.inside (h : Barrier S a u v) (hs : S ⊆ ball a r)
    (hx : x.im < a.im) (hc : Crossed S u v x) : x ∈ ball a r := by
  obtain ⟨g,hg,he,hu,hv⟩ := hc
  let w := (a-x).sqrt
  have hw : w^2 = a-x := Complex.sq_sqrt _
  have hw₁ : 0 ≤ w.re := sqrt_re_nonneg _
  have hw₂ : 0 ≤ w.im := by
    have hh := congrArg Complex.im hw
    rw [sq,mul_im,sub_im] at hh
    by_contra! h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hw₁ h'.le]
  have hl := side_neg (by rw [he _ h.left,sub_im,h.left_im];linarith : 0 ≤ (g u ^ 2).im) hu
  have hr := side_pos (by rw [he _ h.right,sub_im,h.right_im];linarith : 0 ≤ (g v ^ 2).im) hv
  let A := fun z => (g z * conj w).re
  have ht : ContinuousOn A S := Complex.continuous_re.comp_continuousOn (hg.mul continuousOn_const)
  have hz : (0:ℝ) ∈ Icc (A u) (A v) := by
    simp only [A,mem_Icc,mul_re,conj_re,conj_im,mul_neg,sub_neg_eq_add]
    exact ⟨add_nonpos (mul_nonpos_of_nonpos_of_nonneg hl.1 hw₁)
      (mul_nonpos_of_nonpos_of_nonneg hl.2 hw₂),
      add_nonneg (mul_nonneg hr.1 hw₁) (mul_nonneg hr.2 hw₂)⟩
  obtain ⟨z,hz,hz'⟩ := h.connected.intermediate_value h.left h.right ht hz
  by_contra hh
  have hd : Faces (z-x) (a-x) := by
    apply faces_of_close
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,dist_comm a]
    exact (mem_ball.mp (hs hz)).trans_le (not_lt.mp hh)
  have hp := hd.product
  rw [← he z hz,← hw,map_pow,← mul_pow,sq,mul_re,show (g z * conj w).re = 0 from hz'] at hp
  nlinarith [sq_nonneg (g z * conj w).im]

end LeanLibrary.TraceBarrier
