module

public import LeanLibrary.ComplexDynamics.BoundedTransfer.Compare

/-! BoundedTransfer — Trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedTransfer

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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

def Trace (P : ℂ → ℂ) (a : ℂ) (r : ℝ) :=
  ∃ (S : Set ℂ) (u v : ℂ), Barrier S a u v ∧ S ⊆ ball a r ∧
    ∀ z ∈ S, z.im < a.im → P z ∉ baseSet

theorem marked (h : FromMain ang (mH,roots)) (hn : Node (chainPeriod ang n) (mH n) δ P)
    (ha : (ang n:ℂ) ∈ ball (0:ℂ) δ) : param (P (ang n)) = roots n := by
  obtain ⟨a,H,hv,e,hh⟩ := hn.physical
  have hs := h.2.attaches n
  change RationalAttachments.Step _ _ (mH n) _ (mH (n+1),roots n) at hs
  rw [hv] at hs
  obtain ⟨_,_,_,_,he,he'⟩ := aligned hn.period e (h.2.large n) hs
  exact (hh (show (ang n:ℂ) ∈ upper δ from ⟨ha,by simp⟩)).trans (he'.symm.trans he)

/-- The only exclusion asked of the trace concerns the open lower half.
The real endpoints may be parameters of M. -/
theorem chart_bound (h : FromMain ang (mH,roots))
    (hn : Node (chainPeriod ang n) (mH n) δ P)
    (hb : Bounds P δ (chainPeriod ang n) n)
    (hr : closedBall (ang n:ℂ) r ⊆ ball 0 δ) (ht : Trace P (ang n) r)
    (hd : BoundedLimb (P (ang n)) D) :
    diam D ≤ 2 * (2^n * r / (chainPeriod ang n:ℝ)^2) := by
  obtain ⟨S,u,v,b,hs,he⟩ := ht
  have h₀ : 0 < r := (dist_nonneg (x := u) (y := (ang n:ℂ))).trans_lt (mem_ball.mp (hs b.left))
  have hx := marked h hn (hr (mem_closedBall_self h₀.le))
  obtain ⟨E⟩ := tower_exists h.2
  have hw := (E n).data.wake
  have hh := satellite_two h.2 h.1 E n
  have hj := (sides h E n).2.2.2.2
  dsimp only at hw hh hj
  rw [← hx] at hw hh hj
  obtain ⟨_,B,_,hu,ha,hm,_⟩ := classify hw hh
  rw [← hu D hd] at ha hm
  apply b.scale hs hn hb hr (connected_limb hd) ha
  intro z hz hz'
  have hy := hm.subset (mem_image_of_mem param hz')
  have hi : z.im < (ang n:ℂ).im := by
    rw [show (ang n:ℂ).im = 0 by simp]
    exact lt_of_not_ge (fun hp =>
      Set.disjoint_left.mp hj hy.2 (chart_parent hn (hr hz) hp))
  exact ⟨hi,fun hh => he z hh hi hy.1⟩

end LeanLibrary.BoundedTransfer
