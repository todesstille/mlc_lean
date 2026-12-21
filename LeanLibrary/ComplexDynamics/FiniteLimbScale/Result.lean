module

public import LeanLibrary.ComplexDynamics.FiniteLimbScale.Scale

/-! FiniteLimbScale — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteLimbScale

open Complex Function Set Filter Metric Topology

open LeanLibrary.SatelliteTower LeanLibrary.RationalSatelliteChains LeanLibrary.SatelliteNesting
open LeanLibrary.TowerCriticalVisits LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb
open LeanLibrary.LimbParameterTransfer LeanLibrary.BlockFraction LeanLibrary.RotationSheets
open LeanLibrary.RotationTree LeanLibrary.RationalAttachments
variable {n M : ℕ} {m : ℤ} {L : List ℤ}
variable {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.SatelliteSector

/-- Height is n+1. Constants are chosen before the chain and the
continued fraction. The first angle need not be small. -/
def ParameterBound (n M : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {ang mH roots}, FromMain ang (mH,roots) →
    ∀ E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i,
    (∀ i ≤ n, Short M (ang i)) → (∀ i ≤ n, 0 < i → |(ang i : ℝ)| < ε) →
    ∀ {m L}, Valid (m :: L) → ratio (m :: L) = ang 0 →
    ∀ S : Set ℂ, (S ⊆ sectorBody E n ∨ ∃ j ≥ n, S ⊆ levelLocus E j) →
      diam S ≤ C / (|(m:ℝ)| * ∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2)

theorem transfer (hb : RotationUpper 0 M) (hc : RotationUpper n M) :
    ParameterBound n M := by
  obtain ⟨_,_,B,hB,hb⟩ := hb
  obtain ⟨ε,hε,C,hC,hc⟩ := hc
  have hp : 0 < B := by linarith
  have hq : 0 < C := by linarith
  refine ⟨ε,hε,1296*(B+1)*C,by positivity,?_⟩
  intro ang mH roots h E hs ha m L hv he S hS
  have hsub : S ⊆ sectorBody E n := by
    rcases hS with ht|⟨j,hj,ht⟩
    · exact ht
    exact ht.trans (capture h E hj)
  have hpre : ∀ i, Prefix ang mH roots (i+1) :=
    fun _ => ⟨h.1,fun i _ => h.2.attaches i⟩
  have hd := parameter_diameter h E hp.le hq.le
    (hb (hpre 0) (fun i hi => hs i (hi.trans (Nat.zero_le n))) (by intros; omega))
    (hc (hpre n) hs ha)
  have hu := leading_digit hv
  rw [he] at hu
  refine (diam_mono hsub (closed_wake_continuum (E n).data.wake).1.isBounded).trans
    (hd.trans ?_)
  rw [den_product]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 648 * (B+1) * C))
    (sq_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem of_estimates (hb : Estimate 1 M) (hc : Estimate (n+1) M) :
    ParameterBound n M :=
  transfer (upper hb) (upper hc)

theorem primary : ParameterBound 0 1 :=
  of_estimates SignedPrimarySize.first SignedPrimarySize.first

end LeanLibrary.FiniteLimbScale
