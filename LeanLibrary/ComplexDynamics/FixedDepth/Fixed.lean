module

public import LeanLibrary.ComplexDynamics.FixedDepth.Sample

/-! FixedDepth — Fixed. -/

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

theorem Sample.same (s t : Sample n M) (he : ∀ i ≤ n, s.ang i = t.ang i) :
    s.period = t.period ∧ param s.lift = param t.lift := by
  obtain ⟨H,z,hf,_,hr⟩ := s.chain.complete (fun i hi => s.order i (Nat.le_of_lt_succ hi))
  obtain ⟨G,y,hg,_,hu⟩ := t.chain.complete (fun i hi => t.order i (Nat.le_of_lt_succ hi))
  have hh : completed s.ang (n+1) = completed t.ang (n+1) := by
    funext i
    by_cases hi : i < n+1
    · rw [same_angle hi,same_angle hi,he i (Nat.le_of_lt_succ hi)]
    simp [completed,hi]
  constructor
  · unfold period
    rw [← same_period (ang := s.ang) (le_refl (n+1)),hh,same_period le_rfl]
  rw [hh] at hf
  have haz : ∀ i, 1 < (completed t.ang (n+1) i).den := hg.2.large
  have hzy : z = y := congrArg Prod.snd ((chain_from_main haz).unique hf hg)
  rw [s.over,t.over,← hr n (Nat.lt_succ_self _),← hu n (Nat.lt_succ_self _),hzy]

theorem Sample.wake (s : Sample n M) :
    ∃ ξ η k, WakeData ξ η k (param s.lift) ∧ AtMostTwo (mandelbrotSet \ {param s.lift}) := by
  obtain ⟨H,z,hf,_,hr⟩ := s.chain.complete (fun i hi => s.order i (Nat.le_of_lt_succ hi))
  obtain ⟨E⟩ := tower_exists hf.2
  rw [s.over,← hr n (Nat.lt_succ_self _)]
  exact ⟨_,_,_,(E n).data.wake,satellite_two hf.2 hf.1 E n⟩

theorem Sample.mass_pos (s : Sample n M) : 0 < s.mass := by
  obtain ⟨_,_,_,hw,ht⟩ := s.wake
  obtain ⟨_,D,_,hu,hc,_⟩ := classify hw ht
  rw [← hu _ s.bounded] at hc
  obtain ⟨hb,z,hz,he⟩ := s.bounded
  have hm : z ∈ s.limb := he.symm ▸ mem_connectedComponentIn hz
  have hn : z ≠ s.lift := hz.2
  have hd := (dist_pos.mpr hn).trans_le (dist_le_diam_of_mem hb.closure (subset_closure hm) hc)
  rw [diam_closure] at hd
  exact mul_pos hd (pow_pos (by exact_mod_cast s.positive) _)

theorem compare_samples : ∃ K : ℝ, 40 ≤ K ∧
    ∀ {n M} (s t : Sample n M), (∀ i ≤ n, s.ang i = t.ang i) → s.mass ≤ K * t.mass := by
  obtain ⟨K,hK,hh⟩ := transfer
  refine ⟨K,hK,?_⟩
  intro n M s t he
  obtain ⟨hp,hl⟩ := s.same t he
  obtain ⟨_,_,_,hw,ht⟩ := t.wake
  unfold Sample.mass
  rw [hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh hw ht t.bounded hl s.bounded) (sq_nonneg _)

end LeanLibrary.FixedDepth
