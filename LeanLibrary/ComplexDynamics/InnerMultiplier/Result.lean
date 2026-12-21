module

public import LeanLibrary.ComplexDynamics.InnerMultiplier.Radial

/-! InnerMultiplier — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InnerMultiplier

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.SatelliteSector
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.RotationTree LeanLibrary.SchlichtReciprocal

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

/-- A compact subdisk of multipliers, together with the whole segment
to the root, has the square-denominator upper bound at arbitrary height. -/
theorem inside_estimate {s : ℝ} (hs : s < 1) :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ C > (0:ℝ), ∀ {ang mH roots}, FromMain ang (mH,roots) →
    ∀ n : ℕ, (∀ i ≤ n, Written K (ang i)) →
      let p := chainPeriod ang (n+1)
      ∃ x g, param x = roots n ∧ Inside p (mH (n+1)) x g ∧
        (∀ w ∈ disk, ‖g w-x‖ * (p:ℝ)^2 ≤ loss w * C * 2^(n+1)) ∧
        ∀ w ∈ patch s, ‖g w-x‖ * (p:ℝ)^2 ≤ C * 2^(n+1) := by
  obtain ⟨R,hR,K,hK,hh⟩ := rotation_charts
  obtain ⟨C,hC,he⟩ := patch_estimate hR hs
  refine ⟨K,hK,max C (factor R),lt_max_of_lt_left hC,?_⟩
  intro ang mH roots h n hw p
  obtain ⟨P,d,hd,hr,_⟩ := hh h (n+1) (fun i hi => hw i (Nat.le_of_lt_succ hi))
  have ht := h.2.attaches n
  change RationalAttachments.Step _ _ (mH n) _ (mH (n+1),roots n) at ht
  rw [← hr n rfl] at ht
  obtain ⟨g,hg,_,hu,hp⟩ := he (period_positive h n) (h.2.large n) ht d hd
  refine ⟨_,g,hr n rfl,hg,?_,?_⟩
  · intro w hw
    exact (hu w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) (loss_pos w).le) (by positivity))
  · intro w hw
    exact (hp w hw).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

/-- For primary satellites the preferred lift of the root is exactly
the signed internal angle, with no integer change or sheet change. -/
theorem primary_estimate {s : ℝ} (hs : s < 1) :
    ∃ K : ℝ, 2 ≤ K ∧ ∃ C > (0:ℝ), ∀ {θ D c}, Written K θ →
    RationalAttachments.Step 1 θ.den mainCardioid θ (D,c) →
    ∃ g, param θ = c ∧ Inside θ.den D θ g ∧
      ∀ w ∈ patch s, ‖g w-θ‖ * (θ.den:ℝ)^2 ≤ C := by
  obtain ⟨C,_,hh⟩ := setup
  obtain ⟨l,hl⟩ := hh.exists
  obtain ⟨r,K,d⟩ := hl 3
  obtain ⟨B,hB,he⟩ := patch_estimate (target_pos d.regime.1.pos) hs
  refine ⟨K,d.large,B*2,by positivity,?_⟩
  intro θ D c hw ht
  obtain ⟨Q,hq,hc,h₀⟩ := (base_chart r).child d hw ht
  rw [← hc] at ht
  have hn : 1 < θ.den := by
    obtain ⟨m,L,hL,rfl⟩ := hw
    exact BlockFraction.order (fun _ hx => d.large.trans (hL _ hx).le)
  obtain ⟨g,hg,_,_,hp⟩ := he Nat.one_pos hn ht hq.node hq.bounds
  simp only [one_mul,zero_add,pow_one,h₀,id_eq] at hg hp hc
  exact ⟨g,hc,hg,hp⟩

end LeanLibrary.InnerMultiplier
