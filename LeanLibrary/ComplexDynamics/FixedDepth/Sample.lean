module

public import LeanLibrary.ComplexDynamics.FixedDepth.Limits

/-! FixedDepth — Sample. -/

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

/-- All expansions with signed unit numerators are allowed. No choice
between two possible representations of a boundary rational is needed. -/
def Short (M : ℕ) (θ : ℚ) : Prop :=
  ∃ w, w ≠ [] ∧ digits 2 w ∧ w.length ≤ M ∧ valueCF w = θ

theorem Short.encode (hs : Short M θ) :
    ∃ L, L ≠ [] ∧ Valid L ∧ L.length ≤ M ∧ ratio L = θ := by
  obtain ⟨w,hn,hw,hl,rfl⟩ := hs
  obtain ⟨he,hk,hd⟩ := conversion hw (s := 1) (Or.inl rfl) (K := 1) (by norm_num)
  rw [Int.cast_one,one_mul] at he
  refine ⟨_,fun h => hn ?_,?_,hd.le.trans hl,he⟩
  · rw [h] at hd
    exact List.length_eq_zero_iff.mp hd.symm
  intro t ht
  have hh : (1:ℤ) < |t| := by exact_mod_cast hk t ht
  exact_mod_cast (show (2:ℤ) ≤ |t| by omega)

structure Sample (n M : ℕ) where
  ang : ℕ → ℚ
  mH : ℕ → Set ℂ
  roots : ℕ → ℂ
  chain : HighTypeLimb.Prefix ang mH roots (n+1)
  word : ℕ → List ℤ
  nonempty : ∀ i ≤ n, word i ≠ []
  valid : ∀ i ≤ n, Valid (word i)
  length : ∀ i ≤ n, (word i).length ≤ M
  read : ∀ i ≤ n, ratio (word i) = ang i
  lift : ℂ
  over : param lift = roots n
  limb : Set ℂ
  bounded : BoundedLimb lift limb

theorem Sample.order (s : Sample n M) (i) (hi : i ≤ n) : 1 < (s.ang i).den := by
  rw [← s.read i hi]
  have hv := s.valid i hi
  have hn := s.nonempty i hi
  cases he : s.word i with
  | nil => contradiction
  | cons m L => exact BlockFraction.order (he ▸ hv)

def Sample.period (s : Sample n M) := chainPeriod s.ang (n+1)

def Sample.mass (s : Sample n M) := diam s.limb * (s.period:ℝ)^2

def Sample.small (s : Sample n M) (δ : ℝ) :=
  ∀ i ≤ n, 0 < i → ‖(s.ang i:ℂ)‖ < δ

def Uniform (n M : ℕ) :=
  ∃ δ > 0, ∃ C : ℝ, 1 < C ∧ ∀ s : Sample n M, s.small δ → C⁻¹ < s.mass ∧ s.mass < C

theorem Sample.positive (s : Sample n M) : 0 < s.period := by
  unfold period
  have he (k : ℕ) : 0 < chainPeriod s.ang k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos ih (s.ang k).den_pos
  exact he _

theorem Sample.unique (s : Sample n M) : ∃! D, BoundedLimb s.lift D :=
  finite_unique s.chain (fun i hi => s.order i (Nat.le_of_lt_succ hi)) s.over

end LeanLibrary.FixedDepth
