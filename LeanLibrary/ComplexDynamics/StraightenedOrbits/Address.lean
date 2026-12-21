module

public import LeanLibrary.ComplexDynamics.SatellitePlanes.Result

/-! Part I §§5–6. Matching physical orbits and exact periods in arbitrary planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StraightenedOrbits

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks



open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ}

open LeanLibrary.SatellitePlanes

open LeanLibrary.DynamicalRays LeanLibrary.Surgery LeanLibrary.CanonicalRays
open LeanLibrary.MarkedStraightening
variable {P A : Plane} {c e : ℂ} {Φ Ψ : ℂ ≃ₜ ℂ}
open LeanLibrary.RationalLanding LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn

/-- Independence of the choice of a tower over a marked root. -/
theorem same_tip {p' : ℕ → ℕ} {H' : ℕ → Set ℂ} {θ' : ℕ → ℚ} {r' : ℕ → ℂ}
    {T : ∀ i, LevelSector p' H' θ' r' i}
    (hc : c ∈ levelLocus S i) (hd : c ∈ levelLocus T k) (he : r i = r' k) :
    (S i).f c = (T k).f c := by
  have ha := (S i).data.wake
  have hb := (T k).data.wake
  have hs := ((S i).data.portrait _ ((return_locus_compact ha).2.1 hc)).landing.left.landing
  have ht := ((T k).data.portrait _ ((return_locus_compact hb).2.1 hd)).landing.left.landing
  rw [he] at ha
  rw [(ordered_pair_unique ha hb).1] at hs
  exact landing_unique hs ht

/-- Block length in the plane after i deletions. -/
def period (P : Plane) (i j : ℕ) := chainPeriod (P.drop i).angle (j-i)

def tip (P : Plane) (i j : ℕ) (c : ℂ) := ((P.drop i).sectors (j-i)).f c

def small (P : Plane) (i b : ℕ) (c : ℂ) :=
  valueSet (P.drop i).sectors (b-i-1) c

def Chart (P : Plane) (i b : ℕ) (c e : ℂ) (Φ : ℂ ≃ₜ ℂ) :=
  Realizes ((quadraticMap c)^[period P i b]) (small P i b c) e Φ

theorem period_product (P : Plane) (i k : ℕ) :
    chainPeriod P.angle i * chainPeriod (P.drop i).angle k = chainPeriod P.angle (i+k) := by
  induction k with
  | zero => simp [chainPeriod]
  | succ k ih =>
    rw [chainPeriod,← mul_assoc,ih,P.angle_drop,← Nat.add_assoc,chainPeriod]

theorem period_scale (P : Plane) (hi : i ≤ j) :
    chainPeriod P.angle i * period P i j = chainPeriod P.angle j := by
  rw [period,period_product,Nat.add_sub_of_le hi]

theorem period_split (P : Plane) (hi : i ≤ b) (hb : b ≤ j) :
    period P i b * period P b j = period P i j := by
  apply Nat.eq_of_mul_eq_mul_left (all_positive P.main.2 i)
  rw [← mul_assoc,period_scale _ hi,period_scale _ hb,period_scale _ (hi.trans hb)]

theorem period_pos (P : Plane) (i b : ℕ) : 0 < period P i b :=
  all_positive (P.drop i).main.2 _

theorem period_large (P : Plane) (hi : i < b) : 1 < period P i b := by
  unfold period
  rw [show b-i = b-i-1+1 by omega, chainPeriod]
  apply lt_of_lt_of_le ((P.drop i).main.2.large (b-i-1))
  exact Nat.le_mul_of_pos_left _ (all_positive (P.drop i).main.2 _)

theorem index_mark (P : Plane) (i j : ℕ) (c : ℂ) :
    P.mark i j c = deriv ((quadraticMap c)^[period P i j]) (tip P i j c) := rfl

end LeanLibrary.StraightenedOrbits
