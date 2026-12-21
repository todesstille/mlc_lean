module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Separation

/-! ReturnAltitude — Reciprocal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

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


variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

def side (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i) (n : ℕ) :=
  closedWake (E n).a (E n).b (roots n)

theorem origin_clear (h : FromMain ang (mH,roots)) (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (hn : Node (chainPeriod ang n) (mH n) δ P) (hr : 0 < δ)
    (he : ∀ i, n = i+1 → param (P 0) = roots i) :
    param (P 0) ∉ side E n := by
  cases n with
  | zero =>
    have hp : param (P 0) = 1/4 := by
      obtain ⟨a,H,_,e,hh⟩ := hn.physical
      have hk := hh (show (0:ℂ) ∈ upper δ from ⟨mem_ball_self hr,by simp⟩)
      rw [comp_apply,comp_apply,turn_jet.2.1,RotationTree.primary e
        (by exact mem_closedBall_zero_iff.mpr (by simp))] at hk
      rw [hk,cardioidParam]
      ring
    have hc : roots 0 ≠ 1/4 := not_cusp hn.period (h.2.large 0) (h.2.attaches 0).2
    rw [side,wake_formula (E 0).data.wake]
    intro hx
    exact Set.disjoint_left.mp (parent_excluded h.2 h.1 E 0)
      ((mem_insert_iff.mp hx).resolve_left (hp.trans_ne hc.symm)).2
      (chart_parent hn (mem_ball_self hr) (by simp))
  | succ i =>
    rw [he i rfl]
    intro hx
    exact root_excluded (E i).data.wake
      (tower_nesting h.2 E (Nat.lt_succ_self i) hx.2)

theorem reciprocal (h : FromMain ang (mH,roots)) (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (hr : 0 < r) (d : Charted (chainPeriod ang n) n (mH n) r P) (hi : Inward r P)
    (he : ∀ i, n = i+1 → param (P 0) = roots i)
    (hz : z ∈ ball (0:ℂ) (targetR r)) (hm : param (P z) ∈ side E n) :
    0 ≤ z⁻¹.im ∧ z⁻¹.im ≤ lossR r := by
  have hw := (E n).data.wake
  have hf := (E n).data.root
  have hc := (HyperbolicBoundary.frontier_subset hf.1 hf.2.1).2
  have hu := strip hw hc hr d.node.analytic hi (origin_clear h E d.node (target_pos hr) he) hz hm
  refine ⟨?_,hu⟩
  have hx : z.im ≤ 0 := by
    by_contra! hh
    exact (HyperbolicBoundary.frontier_subset hf.1 hf.2.1).2 (by
      have hn := upper_inside d.node hz hh
      unfold side at hm
      rw [wake_formula hw] at hm
      rcases hm with he|ha
      · exact he ▸ hn
      exact False.elim (Set.disjoint_left.mp (parent_excluded h.2 h.1 E n)
        ha.2 (chart_parent d.node hz hh.le)))
  rw [inv_im]
  exact div_nonneg (neg_nonneg.mpr hx) (normSq_nonneg _)

end LeanLibrary.ReturnAltitude
