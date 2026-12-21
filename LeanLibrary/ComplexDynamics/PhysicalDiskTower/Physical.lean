module

public import LeanLibrary.ComplexDynamics.PhysicalDiskTower.Tower

/-! PhysicalDiskTower — Physical. -/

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

variable {w : ℕ → List ℤ} {D : ℕ → ℂ → ℂ}

theorem Blocks.valid (hw : Blocks K θ w n) (hk : 2 ≤ K) (hi : i < n) :
    Valid (w i) := fun _ hx => hk.trans ((hw i hi).2.1 _ hx).le

/-- A single branch works on every deeper full copy on which the child
radius is small, including the case that the child mark is the final one. -/
theorem Tower.previous (d : Tower H θ w D δ n) (hw : Blocks K θ w n)
    (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i) (hi : i+1 < n) :
    ∃ b g, RotationInverse.Branch b g δ ∧
      ∀ j, i+1 ≤ j → j < n → radius S (i+1) j < ‖kappa‖*targetR δ →
        ∀ c ∈ levelLocus S j,
          levelMultiplier S i c = turn (fractions (w i) (g (coordinate S (i+1) c))) := by
  obtain ⟨_,_,he⟩ := hw i (by omega)
  obtain ⟨b,g,hg,ht,_⟩ := (d.next i (by omega)).inverse
  rw [he] at ht
  exact ⟨b,g,hg,fun _ hij hj hs _ hc => parent h.2 S (d.nested e hw hj) hij
    (d.charts _ (by omega)).node ht hs hc⟩

end LeanLibrary.PhysicalDiskTower
