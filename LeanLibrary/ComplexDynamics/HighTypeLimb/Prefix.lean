module

public import LeanLibrary.ComplexDynamics.HighTypeLimb.Fractions

/-! Finite satellite prefixes with no restriction on the tail. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTypeLimb

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

structure Prefix (ang : ℕ → ℚ) (mH : ℕ → Set ℂ) (roots : ℕ → ℂ) (n : ℕ) : Prop where
  start : mH 0 = mainCardioid
  attaches : ∀ i < n, RationalAttachments.Step (chainPeriod ang i) (ang i).den (mH i)
    (ang i) (mH (i+1),roots i)

def completed (ang : ℕ → ℚ) (n i : ℕ) : ℚ := if i < n then ang i else 1/2

theorem same_angle (hi : k < n) : completed ang n k = ang k := ite_eq_left hi

theorem same_period (hi : k ≤ n) : chainPeriod (completed ang n) k = chainPeriod ang k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chainPeriod,chainPeriod,ih (by omega),same_angle (by omega)]

theorem Prefix.complete (h : Prefix ang mH roots n) (hq : ∀ i < n, 1 < (ang i).den) :
    ∃ H R, FromMain (completed ang n) (H,R) ∧ H n = mH n ∧ ∀ i < n, R i = roots i := by
  have hh (i : ℕ) : 1 < (completed ang n i).den := by
    by_cases hi : i < n
    · rw [same_angle hi];exact hq i hi
    rw [completed,ite_eq_right hi]
    norm_num
  obtain ⟨⟨F,z⟩,hf,_⟩ := chain_from_main hh
  have aux (i : ℕ) (hi : i < n) (he : F i = mH i) :
      (F (i+1),z i) = (mH (i+1),roots i) := by
    have hc : IsHypComponent (chainPeriod (completed ang n) i) (F i) := by
      cases i with
      | zero => exact hf.2.initial
      | succ i => exact (hf.2.attaches i).1
    apply (rational_step (period_positive hf i) (hh i) hc).unique (hf.2.attaches i)
    rw [he,same_period hi.le,same_angle hi]
    exact h.attaches _ hi
  have hs (i : ℕ) (hi : i ≤ n) : F i = mH i := by
    induction i with
    | zero => exact (show F 0 = mainCardioid from hf.1).trans h.start.symm
    | succ i ih => exact congrArg Prod.fst (aux i hi (ih (by omega)))
  exact ⟨F,z,hf,hs n le_rfl,fun i hi => congrArg Prod.snd (aux i hi (hs i hi.le))⟩

theorem den_product (ang : ℕ → ℚ) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((ang i).den:ℝ)^2 = (chainPeriod ang n:ℝ)^2 := by
  induction n with
  | zero => simp [chainPeriod]
  | succ n ih => rw [Finset.prod_range_succ,ih,chainPeriod,Nat.cast_mul,mul_pow]

end LeanLibrary.HighTypeLimb
