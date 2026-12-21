module

public import LeanLibrary.ComplexDynamics.TranslatedBands.Tangent

/-! TranslatedBands — Exclusion. -/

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

theorem shifted (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (b₀ : Setup C l μ r K) (d : Charted (chainPeriod ang n) n (mH n) r P)
    (hi : Inward r P) (he : ∀ i, n = i+1 → param (P 0) = roots i)
    (ht : (ang n:ℂ) ∈ ball 0 (targetR r))
    (hl : LargeList K L) (hw : Valid W) (hm : 2 ≤ |(m:ℝ)|)
    (ht' : ang n = ratio (L ++ m::W))
    (hj : K < |((m-j:ℤ):ℝ)|) (hne : (j:ℂ) ≠ offset W)
    (hz : z-j ∈ ball (0:ℂ) (targetR r))
    (ha : param (P (window L m z)) ∈ side E n) :
    0 ≤ (z-j)⁻¹.im ∧ (z-j)⁻¹.im ≤ lossR r := by
  have hv : Valid L := fun a hh => b₀.large.trans (hl a hh).le
  have hn : offset (L ++ [m-j]) ≠ (ang n:ℂ) := by
    rw [ht']
    exact distinct_integer hv hw hm (b₀.large.trans hj.le) hne
  have hv' : LargeList K (L ++ [m-j]) := by
    intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · exact hl _ hk
    rw [List.mem_singleton.mp hk]
    exact hj
  rw [shift_phase L m j] at ha
  exact after_prefix h E b₀ d hi he ht hv' hn hz ha

theorem excluded (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (b₀ : Setup C l μ r K) (d : Charted (chainPeriod ang n) n (mH n) r P)
    (hi : Inward r P) (he : ∀ i, n = i+1 → param (P 0) = roots i)
    (ht : (ang n:ℂ) ∈ ball 0 (targetR r))
    (hl : LargeList K L) (hw : Valid W) (hm : 2 ≤ |(m:ℝ)|)
    (ht' : ang n = ratio (L ++ m::W))
    (hj : K < |((m-j:ℤ):ℝ)|) (hne : (j:ℂ) ≠ offset W)
    (hz : z ∈ diskAt j (rad r)) :
    param (P (window L m z)) ∉ side E n := by
  obtain ⟨hb,hd⟩ := disk_at b₀.regime.1.pos hz
  intro ha
  exact ((deep_iff (deep_nonzero hd)).mp hd).not_ge
    (shifted h E b₀ d hi he ht hl hw hm ht' hj hne hb ha).2

end LeanLibrary.TranslatedBands
