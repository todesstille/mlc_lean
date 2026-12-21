module

public import LeanLibrary.ComplexDynamics.BoundedTransfer.Trace

/-! BoundedTransfer — Result. -/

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

/-- For an infinite tower one may use any parent chart as above. The
constant is independent of the height, the chart and the digits. -/
theorem all_lifts_bound : ∃ K : ℝ, 40 ≤ K ∧
    ∀ {ang mH roots n δ P r y D}, FromMain ang (mH,roots) →
      Node (chainPeriod ang n) (mH n) δ P → Bounds P δ (chainPeriod ang n) n →
      closedBall (ang n:ℂ) r ⊆ ball 0 δ → Trace P (ang n) r →
      param y = roots n → BoundedLimb y D →
      diam D ≤ K * 2^(n+1) * r / (chainPeriod ang n:ℝ)^2 := by
  obtain ⟨K,hK,hh⟩ := transfer
  refine ⟨K,hK,?_⟩
  intro ang mH roots n δ P r y D h hn hb hr ht hy hd
  have ha : (ang n:ℂ) ∈ ball 0 δ := by
    obtain ⟨_,u,_,b,hs,_⟩ := ht
    exact hr (mem_closedBall_self ((dist_nonneg (x := u)).trans (mem_ball.mp (hs b.left)).le))
  have hx := marked h hn ha
  obtain ⟨V,hV,_⟩ := unique_satellite h n hx
  obtain ⟨E⟩ := tower_exists h.2
  have hw := (E n).data.wake
  have hp := satellite_two h.2 h.1 E n
  dsimp only at hw hp
  rw [← hx] at hw hp hy
  apply (hh hw hp hV hy hd).trans
  apply (mul_le_mul_of_nonneg_left (chart_bound h hn hb hr ht hV) (by linarith : 0 ≤ K)).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- All previous hypotheses on the chain concern the first n+1
attachments only. Their product includes the last denominator. -/
theorem finite_bound : ∃ K : ℝ, 40 ≤ K ∧
    ∀ {ang mH roots n δ P C y D}, HighTypeLimb.Prefix ang mH roots (n+1) →
      (∀ i ≤ n, 1 < (ang i).den) →
      Node (chainPeriod ang n) (mH n) δ P → Bounds P δ (chainPeriod ang n) n →
      closedBall (ang n:ℂ) (C / ((ang n).den:ℝ)^2) ⊆ ball 0 δ →
      Trace P (ang n) (C / ((ang n).den:ℝ)^2) →
      param y = roots n → BoundedLimb y D →
      diam D ≤ K * C * 2^(n+1) / (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) := by
  obtain ⟨K,hK,hh⟩ := all_lifts_bound
  refine ⟨K,hK,?_⟩
  intro ang mH roots n δ P C y D h hq hn hb hr ht hy hd
  have hk (i) (hi : i < n+1) := hq i (Nat.le_of_lt_succ hi)
  obtain ⟨H,z,hf,_,he⟩ := h.complete hk
  have hi := Nat.lt_succ_self n
  have hm' (i) (hi : i ≤ n) : H i = mH i := by
    induction i with
    | zero => exact (show H 0 = mainCardioid from hf.1).trans h.start.symm
    | succ i ih =>
      have hc : IsHypComponent (chainPeriod (completed ang (n+1)) i) (H i) := by
        cases i with
        | zero => exact hf.2.initial
        | succ i => exact (hf.2.attaches i).1
      refine congrArg Prod.fst ((rational_step (period_positive hf i) (hf.2.large i) hc).unique
        (hf.2.attaches i) (show RationalAttachments.Step _ _ _ _ (mH (i+1),roots i) from ?_))
      have hl : i < n+1 := by omega
      rw [ih (by omega),same_period hl.le,same_angle hl]
      exact h.attaches _ hl
  have hm := hm' n le_rfl
  have hu := @hh _ _ _ n δ P (C / ((ang n).den:ℝ)^2) y D hf
  rw [hm,same_period hi.le,same_angle hi,he n hi] at hu
  apply (hu hn hb hr ht hy hd).trans
  rw [den_product,chainPeriod,Nat.cast_mul,mul_pow,div_mul_eq_div_div]
  exact le_of_eq (by ring)

end LeanLibrary.BoundedTransfer
