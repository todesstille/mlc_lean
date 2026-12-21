module

public import LeanLibrary.ComplexDynamics.PhysicalDiskTower.Physical

/-! PhysicalDiskTower — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalDiskTower

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RotationTree LeanLibrary.BoundaryExtension LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter LeanLibrary.NeutralCycles
open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition LeanLibrary.NearParabolicFamily
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.LiftedFamily
open LeanLibrary.TwoWakeSides LeanLibrary.WakeBoundary LeanLibrary.MarkedWake
variable {G P : ℂ → ℂ} {ρ : ℝ} {a : ℂ}
open LeanLibrary.ComponentIntersections

open LeanLibrary.DividingGerm

open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
variable {C μ δ K : ℝ} {l n : ℕ} {m : ℤ} {L : List ℤ}
variable {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ}

/-- The parameter formula and the parent formula hold simultaneously
with the same tower, for every pair of indices in range. -/
theorem Tower.actual {w : ℕ → List ℤ} {D : ℕ → ℂ → ℂ}
    (d : Tower H θ w D δ n) (hw : Blocks K θ w n)
    (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i) (hi : i+1 < n) :
    ∃ b g, RotationInverse.Branch b g δ ∧
      ∀ j, i+1 ≤ j → j < n → radius S (i+1) j < ‖kappa‖*targetR δ →
        ∀ c ∈ levelLocus S j,
          let u := coordinate S (i+1) c
          u ∈ ball 0 (targetR δ) ∧ param (D (i+1) u) = c ∧
          levelMultiplier S i c = turn (fractions (w i) (g u)) := by
  obtain ⟨b,g,hg,hh⟩ := d.previous hw h e S hi
  refine ⟨b,g,hg,?_⟩
  intro j hij hj hs c hc
  refine ⟨?_,(d.nested e hw hj).parameter h.2 hij hs hc,hh j hij hj hs c hc⟩
  rw [mem_ball_zero_iff,DividingGerm.coordinate,norm_div,div_lt_iff₀ kappa_pos,mul_comm]
  exact (point_le h.2 hij hc).trans_lt hs

def digitOf (a : ℚ) : ℤ := a.num * (a.den : ℤ)

theorem signed_blocks (θ : ℕ → ℚ)
    (hs : ∀ i < n, (θ i).num = 1 ∨ (θ i).num = -1)
    (hq : ∀ i < n, K < ((θ i).den:ℝ)) :
    Blocks K θ (fun i => [digitOf (θ i)]) n := by
  intro i hi
  refine ⟨by simp,?_,?_⟩
  · intro m hm
    simp only [List.mem_singleton] at hm
    rw [hm,digitOf]
    rcases hs i hi with he|he <;> simpa [he] using hq i hi
  · simp only [ratio,sub_zero,digitOf,Int.cast_mul,Int.cast_natCast]
    refine Eq.trans ?_ (Rat.num_div_den (θ i))
    rcases hs i hi with he|he <;> simp [he,div_eq_mul_inv]

end LeanLibrary.PhysicalDiskTower
