module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Confine

/-! Quantitative confinement in a logarithmic multiplier chart. -/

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

/-- The factor 2 only comes from passing from a radius to a diameter. -/
theorem Barrier.estimate (h : Barrier S a u v) (hs : S ⊆ ball a r)
    (hp : AnalyticOnNhd ℂ P (closedBall a r)) (hi : InjOn P (ball a r))
    (hd : IsPreconnected D) (ha : P a ∈ closure D)
    (he : ∀ x ∈ closedBall a r, P x ∈ D → x.im < a.im ∧ x ∉ S)
    (hc : 0 ≤ C) (hb : ∀ x ∈ ball a r, ‖P x-P a‖ ≤ C) :
    D ⊆ P '' (ball a r ∩ {x | x.im < a.im}) ∧ diam D ≤ 2*C := by
  have ho (x) (hx : x ∈ ball a r) : 𝓝 (P x) ≤ map P (𝓝 x) := by
    have hh := hp x (ball_subset_closedBall hx)
    have hn := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hh).mp
      ⟨_,isOpen_ball.mem_nhds hx,hi⟩
    exact hh.hasStrictDerivAt.map_nhds_eq hn |>.ge
  have hD := h.confine hs hp.continuousOn ho hd ha he
  refine ⟨hD,diam_le_of_subset_closedBall (x := P a) hc ?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hD hz
  rw [mem_closedBall,dist_eq_norm]
  exact hb _ hx.1

theorem Barrier.scale (h : Barrier S a u v) (hs : S ⊆ ball a r)
    (hn : Node p V δ P) (hb : Bounds P δ p n) (hr : closedBall a r ⊆ ball 0 δ)
    (hd : IsPreconnected D) (ha : P a ∈ closure D)
    (he : ∀ x ∈ closedBall a r, P x ∈ D → x.im < a.im ∧ x ∉ S) :
    diam D ≤ 2 * (2^n * r / (p:ℝ)^2) := by
  have h₀ := pos_of_mem_ball (hs h.left)
  have hp := hn.period
  exact (h.estimate hs (hn.analytic.mono hr)
    (hn.injective.mono (ball_subset_closedBall.trans hr)) hd ha he
    (by positivity) (fun x hx => by
      apply (le_div_iff₀ (by positivity : 0 < (p:ℝ)^2)).mpr
      apply (hb _ (hr (ball_subset_closedBall hx)) a
        (hr (mem_closedBall_self h₀.le))).1.trans
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le)
        (by positivity))).2

end LeanLibrary.TraceBarrier
