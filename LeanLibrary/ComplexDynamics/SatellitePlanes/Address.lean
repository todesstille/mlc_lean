module

public import LeanLibrary.ComplexDynamics.ReadingPhysicalMarks.Result

/-! Part I, §§2.1 and 2.5. Successive marked planes and full physical copies. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatellitePlanes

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

/-- Each plane starts at the main component. Sector choices are explicit.
The infinite address merely records all possible finite cutoffs. -/
structure Plane where
  angle : ℕ → ℚ
  comp : ℕ → Set ℂ
  root : ℕ → ℂ
  main : FromMain angle (comp,root)
  sectors : ∀ i, LevelSector (chainPeriod angle) comp angle root i

def fromAngles (θ : ℕ → ℚ) (hq : ∀ i, 1 < (θ i).den) : Plane :=
  let y := (chain_from_main hq).exists.choose
  let h : FromMain θ y := (chain_from_main hq).exists.choose_spec
  ⟨θ,y.1,y.2,h,(tower_exists h.2).some⟩

def Plane.drop (P : Plane) : ℕ → Plane
  | 0 => P
  | b+1 => fromAngles (fun k => P.angle (b+1+k)) fun k => P.main.2.large (b+1+k)

theorem Plane.drop_zero (P : Plane) : P.drop 0 = P := rfl

theorem Plane.angle_drop (P : Plane) (b k : ℕ) :
    (P.drop b).angle k = P.angle (b+k) := by
  cases b with
  | zero => rw [P.drop_zero,Nat.zero_add]
  | succ => rfl

theorem fromAngles_congr {a b : ℕ → ℚ} (e : a = b)
    {h : ∀ i, 1 < (a i).den} {g : ∀ i, 1 < (b i).den} :
    fromAngles a h = fromAngles b g := by cases e; rfl

theorem Plane.drop_add (P : Plane) (b k : ℕ) :
    (P.drop b).drop k = P.drop (b+k) := by
  cases k with
  | zero => rfl
  | succ k =>
    have he : (fun i => (P.drop b).angle (k+1+i)) =
        (fun i => P.angle (b+(k+1)+i)) := by
      funext i
      rw [P.angle_drop, Nat.add_assoc b (k+1)]
    exact fromAngles_congr he (h := fun i => (P.drop b).main.2.large _) (g := fun i => P.main.2.large _)

theorem period_unique (h : SatelliteChain p H θ r) (hp : p 0 = 1) :
    p = chainPeriod θ := by
  funext k
  induction k with
  | zero => exact hp
  | succ k ih => rw [h.periods,ih,chainPeriod]

/-- A fixed preliminary component may itself have arbitrary period. -/
theorem shifted_main (h : SatelliteChain p H θ r)
    (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    FromMain (fun j => θ (i+j+1))
      ((fun j => levelMap S i '' H (i+j+1)), fun j => levelMap S i (r (i+j+1))) := by
  have g := shifted_chain h S i
  have he := period_unique g (Nat.div_self (all_positive h (i+1)))
  rw [he] at g
  exact ⟨starting_image S i,g⟩

end LeanLibrary.SatellitePlanes
