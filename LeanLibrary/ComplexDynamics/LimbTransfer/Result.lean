module

public import LeanLibrary.ComplexDynamics.LimbTransfer.AnyRoot

/-! Transferring the cap estimate to every logarithmic lift of the root. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

theorem all_lifts :
    ∃ c > (0:ℝ), ∃ K : ℝ, 2 ≤ K ∧
      ∀ {ang mH roots}, FromMain ang (mH,roots) → ∀ n : ℕ,
        (∀ i ≤ n, Written K (ang i)) → ∀ y, param y = roots n →
        let p := chainPeriod ang (n+1)
        ∃ D, BoundedLimb y D ∧ InjOn param (insert y D) ∧
          (param '' D ∩ mH (n+1)).Nonempty ∧ c/2^(n+1)/(p:ℝ)^2 ≤ diam D := by
  obtain ⟨R,hR,K,hK,hh⟩ := rotation_charts
  obtain ⟨r,hr⟩ := angle_radius
  let ρ := min R (r/4)
  have hρ : 0 < ρ := lt_min hR (by linarith [hr.pos])
  have hs : ρ ≤ R := min_le_left _ _
  refine ⟨ρ/160,by positivity,K,hK,?_⟩
  intro ang mH roots h n hw y hy p
  obtain ⟨P,d,hd,he,_⟩ := hh h (n+1) (fun i hi => hw i (Nat.le_of_lt_succ hi))
  have hs' := h.2.attaches n
  change RationalAttachments.Step _ _ (mH n) _ (mH (n+1),roots n) at hs'
  rw [← he n rfl] at hs' hy
  have d' := shrink_cap d hs
  obtain ⟨hc,hm⟩ := d'.part hρ
  have hb : Bounds P ρ p (n+1) := fun _ hx _ hy =>
    hd _ (ball_subset_ball hs hx) _ (ball_subset_ball hs hy)
  have hp : (0:ℝ) < p := by exact_mod_cast d'.period
  have hsml (u) (hu : u ∈ cap P ρ) (v) (hv : v ∈ cap P ρ) : dist u v < r := by
    refine (cap_upper d'.period hb hu hv).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    have hl : 2*ρ < r := by linarith [min_le_right R (r/4),hr.pos]
    exact (mul_lt_mul_of_pos_left hl (by positivity : 0 < (2:ℝ)^(n+1))).trans_le
      ((mul_le_mul_of_nonneg_right (product_lower h _) hr.pos.le).trans_eq (mul_comm ..))
  obtain ⟨D,hD,hi,ht,hl⟩ := move_limb hr (period_positive h n) (h.2.large n) hs'
    hc hm (meets_center d' hρ) hy hsml
  obtain ⟨z,hz⟩ := hc.nonempty
  refine ⟨D,hD,hi,⟨param z,ht (mem_image_of_mem param hz),hm hz⟩,?_⟩
  have hh' := (cap_diameter d'.period hρ hb).1.trans hl
  change ρ/(4*2^(n+1))/(p:ℝ)^2 ≤ 40 * diam D at hh'
  rw [show ρ/160/2^(n+1)/(p:ℝ)^2 = (ρ/(4*2^(n+1))/(p:ℝ)^2)/40 by ring]
  linarith

end LeanLibrary.LimbTransfer
