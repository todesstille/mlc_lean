module

public import LeanLibrary.ComplexDynamics.SatellitePlanes.Products

/-! SatellitePlanes — Result. -/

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

/-- The subscript of the last angle is n, so that the paper's copy length
is n+1. The absolute period index j of a mark is unchanged. -/
def Plane.X (P : Plane) (i n : ℕ) := levelLocus (P.drop i).sectors (n-i)

def Plane.mark (P : Plane) (i j : ℕ) := levelMultiplier (P.drop i).sectors (j-i)

def Plane.rad (P : Plane) (i j n : ℕ) := radius (P.drop i).sectors (j-i) (n-i)

def Plane.q (P : Plane) (j : ℕ) : ℝ := (P.angle j).den

def Plane.straighten (P : Plane) (i b : ℕ) := levelMap (P.drop i).sectors (b-i-1)

theorem Plane.q_one (P : Plane) (j : ℕ) : 1 ≤ P.q j := by
  unfold q
  exact_mod_cast (P.angle j).den_pos

theorem Plane.q_pos (P : Plane) (j : ℕ) : 0 < P.q j :=
  zero_lt_one.trans_le (P.q_one j)

theorem Plane.q_drop (P : Plane) (i j : ℕ) : (P.drop i).q j = P.q (i+j) := by
  rw [q,q,angle_drop]

theorem Plane.rad_pos (P : Plane) (i : ℕ) (hj : j ≤ n) : 0 < P.rad i j n :=
  radius_pos (P.drop i).main.2 _ (Nat.sub_le_sub_right hj i)

theorem Plane.shift (P : Plane) (hb : i < b) (k : ℕ) :
    (P.drop b).angle k = (P.drop i).angle (b-i-1+k+1) := by
  rw [P.angle_drop,P.angle_drop,show i+(b-i-1+k+1) = b+k by omega]

theorem Plane.image (P : Plane) (hb : i < b) (hn : b ≤ n) :
    P.straighten i b '' P.X i n = P.X b n := by
  have hh := copy_image (P.drop i).main.2 (P.drop i).sectors _ (P.shift hb) (n-b)
  rw [show b-i-1+(n-b)+1 = n-i by omega] at hh
  exact hh

theorem Plane.shrink_drop (P : Plane) (b : ℕ) :
    Shrinks P.sectors ↔ Shrinks (P.drop b).sectors := by
  cases b with
  | zero => rfl
  | succ b =>
    apply shrink_shift P.main.2 P.sectors b
    intro k
    rw [P.angle_drop,show b+1+k = b+k+1 by omega]

theorem Plane.word (P : Plane) {Q : ℝ} (hs : Signed P.angle n)
    (hq : High Q P.angle n) (hi : i ≤ n) :
    Signed (P.drop i).angle (n-i) ∧ High Q (P.drop i).angle (n-i) := by
  constructor
  · intro j hj
    rw [P.angle_drop]
    exact hs _ (by omega)
  · intro j hj
    rw [P.angle_drop]
    exact hq _ (by omega)

end LeanLibrary.SatellitePlanes
