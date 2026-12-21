module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Result

/-! Parent components and the upper side of logarithmic charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TowerBarrier

open LeanLibrary.TraceBarrier LeanLibrary.ChildInWake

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

variable {period : ℕ → ℕ}

theorem root_excluded (hw : WakeData ξ η k c) : c ∉ openWake ξ η c := by
  have hh : c ∈ mandelbrotSet ∩ frontier (openWake ξ η c) := by
    rw [root_in_plane hw]; exact mem_singleton _
  exact fun hc => hh.2.2 (by rwa [(wake_open hw).interior_eq])

/-- The wake at any level misses the entire closed parent, including its
attachment to the preceding level. -/
theorem parent_excluded (h : SatelliteChain period mH ang roots)
    (hs : mH 0 = mainCardioid) (E : ∀ i, LevelSector period mH ang roots i)
    (n : ℕ) : Disjoint (sectorOpen E n) (closure (mH n)) := by
  have hw := (E n).data.wake
  cases n with
  | zero =>
    rw [hs]
    exact (wake_milnor_side hw).2
  | succ i =>
    obtain ⟨hc,hm,_,_⟩ := child_properties (E i).data.root
    have hr := (E (i+1)).data.root
    have hf := LeanLibrary.HyperbolicBoundary.frontier_subset hr.1 hr.2.1
    have hn : roots (i+1) ∉ mH (i+1) := by
      intro hx
      obtain ⟨a,_,he⟩ := (E i).data.root.1
      rw [he] at hx
      exact hf.2 (locus_interior _ (connectedComponentIn_subset _ _ hx))
    apply Set.disjoint_left.mpr
    intro z hz hcl
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hcl _ ((wake_open hw).mem_nhds hz)
    have hi := connected_side (wake_open hw) (root_in_plane hw) hc hm hn ⟨y,hy',hy⟩
    have ht : roots i ∈ closure (mH (i+1)) := (h.attaches i).2.1.2
    exact root_excluded (E i).data.wake
      (tower_nesting h E (Nat.lt_succ_self i) (closure_mono hi ht))

theorem chart_parent (h : Node p V r P) (hx : x ∈ ball (0:ℂ) r) (hy : 0 ≤ x.im) :
    param (P x) ∈ closure V := by
  obtain ⟨a,H,rfl,e,hh⟩ := h.physical
  rw [← e.image]
  exact ⟨_,closed_upper hy,(hh (show x ∈ upper r from ⟨hx,hy⟩)).symm⟩

end LeanLibrary.TowerBarrier
