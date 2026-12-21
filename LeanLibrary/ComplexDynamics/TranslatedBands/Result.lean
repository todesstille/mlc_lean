module

public import LeanLibrary.ComplexDynamics.TranslatedBands.Range

/-! TranslatedBands — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TranslatedBands

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude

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


variable {W : List ℤ} {j : ℤ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

/-- Uniform constants suffice for all heights and all signs.
Inside a disk of radius A in the last-digit coordinate, every integer
apart from the marked phase carries an excluded tangent disk. The
condition on |m| is linear in A. -/
theorem translated_bands :
    ∃ R > 0, ∃ K : ℝ, 2 ≤ K ∧ ∃ B > 0, ∃ ρ > 0,
    ∀ {ang mH roots}, FromMain ang (mH,roots) →
      ∀ n : ℕ, (∀ i < n, Written K (ang i)) →
      ∃ P, Node (chainPeriod ang n) (mH n) R P ∧ Bounds P R (chainPeriod ang n) n ∧
        ∀ E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i,
        ∀ {L : List ℤ} {m : ℤ} {W : List ℤ} {A : ℝ}, LargeList K L → Valid W →
          1 ≤ A → K + A < |(m:ℝ)| → ang n = ratio (L ++ m::W) →
          let Q := fun z => param (P (window L m z))
          (ang n:ℂ) ∈ ball 0 R ∧
          (∀ z, ‖z‖ ≤ A → Q z ∈ side E n → -B ≤ z.im ∧ z.im ≤ 0) ∧
          ∀ j : ℤ, |(j:ℝ)| ≤ A → (j:ℂ) ≠ offset W →
            (∀ z : ℂ, z-j ∈ ball (0:ℂ) R → Q z ∈ side E n →
              0 ≤ (z-j)⁻¹.im ∧ (z-j)⁻¹.im ≤ B) ∧
            Disjoint (diskAt j ρ) (Q ⁻¹' side E n) := by
  obtain ⟨C,_,hh⟩ := setup
  obtain ⟨l,hl⟩ := hh.exists
  obtain ⟨r,K,b₀⟩ := hl 3
  have hr := b₀.regime.1.pos
  refine ⟨targetR r,target_pos hr,K,b₀.large,lossR r,loss_pos hr,rad r,rad_pos hr,?_⟩
  intro ang mH roots h n hw
  obtain ⟨P,d,hi,he⟩ := inward_chart h b₀ hw
  refine ⟨P,d.node,d.bounds,?_⟩
  intro E L m W A hL hW hA hm ht Q
  have ht' : (ang n:ℂ) ∈ ball 0 (targetR r) := by
    rw [ht]
    exact central_angle b₀ hL hW (by linarith)
  have h₁ : 2 ≤ |(m:ℝ)| := by linarith [b₀.large]
  refine ⟨ht',fun z hz => window_band h E b₀ d hi he ht' hL hW h₁ ht (central_input b₀ hm hz),?_⟩
  intro j hj hn
  have h₂ := shift_large hm hj
  exact ⟨fun _ => shifted h E b₀ d hi he ht' hL hW h₁ ht h₂ hn,
    Set.disjoint_left.mpr fun _ hz => excluded h E b₀ d hi he ht' hL hW h₁ ht h₂ hn hz⟩

end LeanLibrary.TranslatedBands
