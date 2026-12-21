module

public import LeanLibrary.ComplexDynamics.PhysicalDiskTower.Links

/-! PhysicalDiskTower — Tower. -/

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

/-- A description of the first n rotations. The lengths and all signs
can differ, including between successive levels. -/
def Blocks (K : ℝ) (θ : ℕ → ℚ) (w : ℕ → List ℤ) (n : ℕ) :=
  ∀ i < n, w i ≠ [] ∧ LargeList K (w i) ∧ ratio (w i) = θ i

theorem Blocks.restrict (hw : Blocks K θ w n) (hi : i ≤ n) : Blocks K θ w i :=
  fun _ hj => hw _ (hj.trans_le hi)

theorem Blocks.short_angle (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : i < n) : (θ i:ℂ) ∈ ball 0 (targetR δ) := by
  obtain ⟨hne,hl,he⟩ := hw _ hi
  rw [← he]
  cases hx : w i with
  | nil => exact (hne hx).elim
  | cons m L =>
    rw [hx] at hl
    exact (small_first e.large (target_pos e.regime.1.pos) e.fits hl).2

structure Tower (H : ℕ → Set ℂ) (θ : ℕ → ℚ) (w : ℕ → List ℤ)
    (D : ℕ → ℂ → ℂ) (δ : ℝ) (n : ℕ) : Prop where
  first : D 0 = id
  charts : ∀ i ≤ n, Charted (chainPeriod θ i) i (H i) δ (D i)
  next : ∀ i < n, Link (D i) (D (i+1)) (w i) δ

theorem coherent (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) : ∃ D, Tower H θ w D δ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => id,rfl,?_,fun i hi => (by omega)⟩
    intro i hi
    rw [show i = 0 by omega,show H 0 = mainCardioid from h.1]
    exact base_chart δ
  | succ n ih =>
    obtain ⟨D,d⟩ := ih (hw.restrict (Nat.le_succ _))
    have step : ∃ Q, Charted (chainPeriod θ (n+1)) (n+1) (H (n+1)) δ Q ∧
        Link (D n) Q (w n) δ := by
      obtain ⟨hne,hl,he⟩ := hw n (Nat.lt_succ_self _)
      have hs : RationalAttachments.Step (chainPeriod θ n) (θ n).den (H n)
          (θ n) (H (n+1),r n) := h.2.attaches n
      rw [chainPeriod,← he]
      rw [← he] at hs
      cases hu : w n with
      | nil => exact (hne hu).elim
      | cons m L =>
        rw [hu] at hs hl
        exact next_chart (d.charts _ le_rfl) e hl hs
    obtain ⟨Q,hq,hL⟩ := step
    refine ⟨Function.update D (n+1) Q,by simp [d.first],?_,?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|hlt
      · simpa only [update_self] using hq
      rw [update_of_ne hlt.ne]
      exact d.charts _ (by omega)
    · intro i hi
      rw [update_of_ne hi.ne]
      rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
      · rw [update_self]; exact hL
      rw [update_of_ne (by omega : i+1 ≠ n+1)]
      exact d.next i hlt

theorem Tower.nested (d : Tower H θ w D δ n)
    (e : RotationTree.Setup C l μ δ K) (hw : Blocks K θ w n) (hj : j < n) :
    Charts (chainPeriod θ) H θ D (targetR δ) i j := by
  have hp := e.regime.1
  refine ⟨target_pos hp.pos,?_,fun k _ hk => (d.charts k (by omega)).node,?_,
    fun k _ hk => hw.short_angle e (by omega)⟩
  · rw [kappa_length]
    unfold targetR scaleR
    nlinarith [hp.pos,hp.small,Real.pi_lt_d2,Real.pi_pos]
  · intro k _ hk
    rw [← (hw k (by omega)).2.2]
    obtain ⟨_,_,_,ht,_⟩ := (d.next k (by omega)).inverse
    exact ⟨_,ht⟩

end LeanLibrary.PhysicalDiskTower
