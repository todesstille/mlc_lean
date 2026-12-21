module

public import LeanLibrary.ComplexDynamics.StripCuts.Join

/-! StripCuts — Trapping. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StripCuts

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude LeanLibrary.TranslatedBands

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


variable {W : List ℤ} {i j : ℤ} {X Y : Set ℂ} {B₀ ρ t : ℝ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

def Cuts (X : Set ℂ) (P : ℂ → ℂ) (a : ℂ) (r : ℝ) :=
  ∃ (S : Set ℂ) (u v : ℂ), Barrier S a u v ∧ S ⊆ ball a r ∧
    ∀ z ∈ S, z.im < a.im → param (P z) ∉ X

theorem traps : ∃ K : ℝ, 40 ≤ K ∧
    ∀ {ang mH roots n δ P r y D}, FromMain ang (mH,roots) →
      ∀ E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i,
      Node (chainPeriod ang n) (mH n) δ P → Bounds P δ (chainPeriod ang n) n →
      closedBall (ang n:ℂ) r ⊆ ball 0 δ → Cuts (side E n) P (ang n) r →
      param y = roots n → BoundedLimb y D →
      diam D ≤ K * 2^(n+1) * r / (chainPeriod ang n:ℝ)^2 := by
  obtain ⟨K,hK,hh⟩ := transfer
  refine ⟨K,hK,?_⟩
  intro ang mH roots n δ P r y D h E hn hb hr ht hy hd
  obtain ⟨S,u,v,b,hs,he⟩ := ht
  have hx := marked h hn (hr (mem_closedBall_self (pos_of_mem_ball (hs b.left)).le))
  have hw := (E n).data.wake
  have hp := satellite_two h.2 h.1 E n
  have hj := (sides h E n).2.2.2.2
  unfold ReturnAltitude.side at he
  dsimp only at hw hp hj
  rw [← hx] at hw hp hj hy he
  obtain ⟨_,V,hV,_,ha,hm,_⟩ := classify hw hp
  have hx' (z) (hz : z ∈ closedBall (ang n:ℂ) r) (hz' : P z ∈ V) :
      z.im < (ang n:ℂ).im ∧ z ∉ S := by
    have hu := hm.subset (mem_image_of_mem param hz')
    have hi : z.im < (ang n:ℂ).im := by
      rw [show (ang n:ℂ).im = 0 by simp]
      exact lt_of_not_ge (fun h₀ =>
        Set.disjoint_left.mp hj hu.2 (chart_parent hn (hr hz) h₀))
    exact ⟨hi,fun hh => he z hh hi ⟨hu.1,subset_closure hu.2⟩⟩
  apply (hh hw hp hV hy hd).trans
  apply (mul_le_mul_of_nonneg_left (b.scale hs hn hb hr (connected_limb hV) ha hx')
    (by linarith : 0 ≤ K)).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

end LeanLibrary.StripCuts
