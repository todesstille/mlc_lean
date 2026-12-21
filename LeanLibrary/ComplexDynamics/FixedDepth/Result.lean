module

public import LeanLibrary.ComplexDynamics.FixedDepth.Failure

/-! FixedDepth — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedDepth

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


variable {W : List ℤ} {d : ℕ → ℤ} {w : ℕ → List ℤ} {M : ℕ} {φ : ℕ → ℕ}

/-- Diameter bounds for bounded signed lengths on finite chains.
The small-angle restriction starts only at the second attachment.
Every logarithmic lift is included. -/
def Estimate (N M : ℕ) :=
  ∃ ε > 0, ∃ C : ℝ, 1 < C ∧
    ∀ {ang mH roots n}, n+1 = N → HighTypeLimb.Prefix ang mH roots (n+1) →
      (∀ i ≤ n, Short M (ang i)) → (∀ i ≤ n, 0 < i → |(ang i:ℝ)| < ε) →
      ∀ y, param y = roots n → (∃! D, BoundedLimb y D) ∧
        ∀ D, BoundedLimb y D →
          C⁻¹ / (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2) < diam D ∧
          diam D < C / (∏ i ∈ Finset.range (n+1), ((ang i).den:ℝ)^2)

theorem Uniform.estimate (h : Uniform n M) : Estimate (n+1) M := by
  obtain ⟨ε,hε,C,hC,hh⟩ := h
  refine ⟨ε,hε,C,hC,?_⟩
  intro ang mH roots l hl ha hw hs y hy
  obtain rfl := Nat.succ.inj hl
  have he (i) (hi : i ≤ l) := (hw i hi).encode
  choose! w hn hv hd hr using he
  have hq (i) (hi : i < l+1) : 1 < (ang i).den := by
    have hu := Nat.le_of_lt_succ hi
    rw [← hr i hu]
    cases h' : w i with
    | nil => exact False.elim (hn i hu h')
    | cons => exact BlockFraction.order (h' ▸ hv i hu)
  refine ⟨finite_unique ha hq hy,?_⟩
  intro D hD
  let s : Sample l M := ⟨ang,mH,roots,ha,w,hn,hv,hd,hr,y,hy,D,hD⟩
  have ht : s.small ε := by
    intro i hi hp
    change ‖(ang i:ℂ)‖ < ε
    simpa using hs i hi hp
  have hp : 0 < (chainPeriod ang (l+1):ℝ)^2 :=
    pow_pos (by exact_mod_cast (show 0 < chainPeriod ang (l+1) from s.positive)) _
  rw [den_product,div_lt_iff₀ hp,lt_div_iff₀ hp]
  exact hh s ht

end LeanLibrary.FixedDepth
