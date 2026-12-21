module

public import LeanLibrary.ComplexDynamics.RotationTree.Cap

/-! The rotation-plane estimate on a physical subregion at arbitrary height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem meets_center (h : Node p V r P) (hr : 0 < r) :
    P 0 ∈ closure (cap P r) := by
  apply mem_closure_image (h.analytic _ (mem_ball_self hr)).continuousAt
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨hz,hi⟩ := point (lt_min hr hε)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (mem_ball.mp hz)
  exact ⟨_,⟨mem_ball.mpr ha,hi⟩,by rwa [dist_comm]⟩

/-- All entries are large, with either sign, and the lengths of individual
blocks may be arbitrary. The upper bound here applies to the actual cap.
Only the lower bound is automatic for a containing bounded limb. -/
theorem rotation_charts :
    ∃ R > 0, ∃ K : ℝ, 2 ≤ K ∧
      ∀ {ang mH roots}, FromMain ang (mH,roots) → ∀ n : ℕ,
        (∀ i < n, Written K (ang i)) →
        let p := chainPeriod ang n
        ∃ P, Node p (mH n) R P ∧ Bounds P R p n ∧
          (∀ i, n = i+1 → param (P 0) = roots i) ∧
          IsConnected (cap P R) ∧ P 0 ∈ closure (cap P R) ∧
          MapsTo param (cap P R) (mH n) ∧
          R/(4*2^n)/(p:ℝ)^2 ≤ diam (cap P R) ∧ diam (cap P R) ≤ 2^n*(2*R)/(p:ℝ)^2 := by
  obtain ⟨C,_,hh⟩ := setup
  obtain ⟨l,hl⟩ := hh.exists
  obtain ⟨r,K,b₀⟩ := hl 3
  have hr := target_pos b₀.regime.1.pos
  refine ⟨_,hr,K,b₀.large,?_⟩
  intro ang mH roots h n hw p
  obtain ⟨P,d,he⟩ := actual_chart h b₀ hw
  obtain ⟨hc,hm⟩ := d.node.part hr
  exact ⟨P,d.node,d.bounds,he,hc,meets_center d.node hr,hm,
    cap_diameter d.node.period hr d.bounds⟩

end LeanLibrary.RotationTree
