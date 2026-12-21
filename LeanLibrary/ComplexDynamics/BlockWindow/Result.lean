module

public import LeanLibrary.ComplexDynamics.BlockWindow.Crossing

/-! BlockWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockWindow

open LeanLibrary.TraceBarrier LeanLibrary.BoundedTransfer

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


variable {W : List ℤ}

theorem radius_fits (hl : Valid L) (hw : Valid W) (hm : 2 ≤ |(m:ℝ)|)
    (hr : 0 < δ) (hd : 5*C ≤ δ/2*(|(m:ℝ)|-2)^2)
    (ha : offset (L ++ m::W) ∈ ball (0:ℂ) (δ/2)) :
    closedBall (offset (L ++ m::W))
      (5*C*(size W:ℝ)^2 / (size (L ++ m::W):ℝ)^2) ⊆ ball 0 δ := by
  apply closedBall_subset_ball'
  have he : 5*C*(size W:ℝ)^2 / (size (L ++ m::W):ℝ)^2 ≤ δ/2 := by
    rw [div_le_iff₀ (pow_pos (size_pos _) _)]
    apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (order_lower hl hw hm) (by positivity)
  linarith [mem_ball.mp ha]

/-- At every height, a bounded crossing in the rescaled coordinate
controls all lifted limbs for every continuation W that fits the parent
chart. Only the denominator of W enters the loss. -/
theorem finite_upper : ∃ K : ℝ, 1 < K ∧
    ∀ {ang mH roots n δ P L m W C y D}, HighTypeLimb.Prefix ang mH roots (n+1) →
      (∀ i ≤ n, 1 < (ang i).den) →
      Node (chainPeriod ang n) (mH n) δ P → Bounds P δ (chainPeriod ang n) n →
      ang n = ratio (L ++ m::W) → Valid L → Valid W →
      1 ≤ C → 4*C+4 ≤ |(m:ℝ)| → 0 < δ → 5*C ≤ δ/2*(|(m:ℝ)|-2)^2 →
      (ang n:ℂ) ∈ ball (0:ℂ) (δ/2) → Crossing (P ∘ window L m) C →
      param y = roots n → BoundedLimb y D →
      diam D ≤ K * C * (size W:ℝ)^2 * 2^(n+1) /
        (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) := by
  obtain ⟨K,hK,hh⟩ := finite_bound
  refine ⟨5*K,by linarith,?_⟩
  intro ang mH roots n δ P L m W C y D h hq hn hb he hl hw hC hm hr hd ha ht hy hD
  have hx := @hh _ _ _ n δ P (5*C*(size W:ℝ)^2) y D h hq hn hb
  have ha' := ha
  rw [he] at ha'
  have hi := radius_fits hl hw (by linarith : 2 ≤ |(m:ℝ)|) hr hd ha'
  have hj := transported hl hw hC hm ht
  simp only [offset,size,← he] at hi hj
  apply (hx hi hj hy hD).trans
  exact le_of_eq (by ring)

end LeanLibrary.BlockWindow
