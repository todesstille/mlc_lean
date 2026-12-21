module

public import LeanLibrary.ComplexDynamics.ParentLogExpansion.Kernel

/-! ParentLogExpansion — Expansion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentLogExpansion

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

/-- The signed block determines the center and the exact quadratic scale. -/
def scaled (a M : ℂ) (q : ℝ) : ℂ := (q:ℂ)^2*(a-M)

theorem expand (hg : RotationInverse.Branch f g δ) (hd : δ ≤ 1/100)
    (hu : u ∈ ball 0 (targetR δ)) (hv : Valid L) :
    let a := turnLog (ratio L)
    let M := kappa * fractions L (g u)
    let X := scaled a M (size L)
    ‖X‖ ≤ 4*‖kappa*u‖ ∧ ‖X-kappa*u‖ ≤ error δ * ‖kappa*u‖^2 := by
  intro a M X
  obtain ⟨b,hb,he⟩ := BlockFraction.normal hv
  obtain ⟨h₁,h₂⟩ := substitution hg hd hu hb
  have hx : X = -kappa*kernel b (g u) := by
    have hh := he (g u) (ball_subset_ball (by linarith : δ ≤ 1) ((inverse_data hg).1 hu))
    have ha : a = kappa * offset L := rfl
    have hn := size_ne L
    unfold X M scaled
    rw [ofReal_natCast,ha,hh]
    field_simp
    ring
  have hp := error_ge hg.pos
  have hk : 1 ≤ ‖kappa‖ := by rw [kappa_length]; linarith [Real.pi_gt_three]
  rw [hx,show -kappa * kernel b (g u)-kappa*u = -kappa*(kernel b (g u)+u) by ring,
    norm_mul,norm_mul,norm_mul,norm_neg]
  constructor
  · exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq (by ring)
  · calc
      _ ≤ ‖kappa‖*(error δ * ‖u‖^2) := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
      _ ≤ ‖kappa‖^2*(error δ * ‖u‖^2) := by
        have hle : ‖kappa‖ ≤ ‖kappa‖^2 := by nlinarith
        gcongr
      _ = _ := by ring

/-- Bending of both lifts follows by taking just one real part.
No lower bound for either real part is required. -/
theorem bending {q : ℝ} (hq : 0 < q) (ha : A.re = 0)
    (hz : 0 ≤ z.re) (hm : 0 ≤ M.re)
    (h₁ : ‖scaled A M q‖ ≤ 4*‖z‖) (h₂ : ‖scaled A M q-z‖ ≤ C*‖z‖^2) :
    z.re + q^2*M.re ≤ C*‖z‖^2 ∧ z.re ≤ C*‖z‖^2 ∧
    M.re ≤ C*(‖z‖/q)^2 ∧ ‖M-A‖ ≤ 4*‖z‖/q^2 := by
  have he : (scaled A M q-z).re = -(q^2*M.re+z.re) := by
    rw [scaled,← ofReal_pow,sub_re,mul_re,ofReal_re,ofReal_im,sub_re,ha];ring
  have hb := (abs_re_le_norm _).trans h₂
  rw [he,abs_neg,abs_of_nonneg (by positivity)] at hb
  rw [scaled,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hq] at h₁
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < q^2),
    le_div_iff₀ (by positivity : 0 < q^2),norm_sub_rev M A]
  have hp : 0 ≤ q^2*M.re := by positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end LeanLibrary.ParentLogExpansion
