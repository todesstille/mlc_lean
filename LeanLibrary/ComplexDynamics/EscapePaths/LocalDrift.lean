module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingTime

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

/-- Coefficient of z² in the normalization with critical value one. -/
def normalizedCoeff (g : ℂ → ℂ) : ℂ := criticalValue * deriv (slopeMap g) 0

theorem normalizedCoeff_bounds (h : Based g S) :
    4/27 ≤ ‖normalizedCoeff g‖ ∧ ‖normalizedCoeff g‖ ≤ 14/27 := by
  obtain ⟨hl,hu⟩ := coefficient_bounds h.base
  rw [normalizedCoeff,norm_mul,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  constructor <;> linarith

theorem normalized_unit (h : Based g S) : deriv (normalizeValue g) 0 = 1 := by
  have hh := base_data h.base
  have hd : HasDerivAt g 1 (criticalValue * 0) := by
    rw [mul_zero,← hh.tangent]
    exact (hh.analytic _ (mem_ball_self (by norm_num))).differentiableAt.hasDerivAt
  have he := (hd.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul criticalValue)).div_const criticalValue
  unfold normalizeValue
  simpa only [comp_def,one_mul,mul_one,div_self cv_nonzero] using he.deriv

theorem normalized_drift (h : Based g S) : Drift (normalizeValue g) (normalizedCoeff g) := by
  have hn := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 4/27).trans_le (normalizedCoeff_bounds h).1)
  have hh := base_data h.base
  have he : slopeMap g 0 = 1 := by rw [slopeMap,dslope_same,hh.tangent]
  have ha := (hh.analytic _ (mem_ball_self (by norm_num))).dslope 0
  have hb : Tendsto (fun z : ℂ => criticalValue*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := criticalValue)).mul
      (tendsto_id (α := ℂ) (x := 𝓝 0))
  have hs : Tendsto (fun z : ℂ => slopeMap g (criticalValue*z)) (𝓝 0) (𝓝 1) := by
    rw [← he]; exact ha.continuousAt.tendsto.comp hb
  have hd := (tendsto_const_nhds (x := criticalValue)).mul
    ((ha.dslope 0).continuousAt.tendsto.comp hb)
  change Tendsto _ _ (𝓝 (criticalValue * dslope (slopeMap g) 0 0)) at hd
  rw [dslope_same] at hd
  have ht := hd.div ((tendsto_const_nhds (x := normalizedCoeff g)).mul hs) (by rwa [mul_one])
  rw [mul_one,← show normalizedCoeff g = criticalValue * deriv (slopeMap g) 0 from rfl,div_self hn] at ht
  refine ⟨hn,(ht.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (hs.eventually (isOpen_ne.eventually_mem one_ne_zero)).filter_mono nhdsWithin_le_nhds]
      with z hz hv
  change z ≠ 0 at hz
  change slopeMap g (criticalValue*z) ≠ 0 at hv
  have h₁ := sub_smul_dslope g 0 (criticalValue*z)
  have h₂ := sub_smul_dslope (slopeMap g) 0 (criticalValue*z)
  simp only [sub_zero,smul_eq_mul,hh.zero,he] at h₁ h₂
  change criticalValue*z * slopeMap g (criticalValue*z) = _ at h₁
  change criticalValue * dslope (slopeMap g) 0 (criticalValue*z) / (normalizedCoeff g * slopeMap g (criticalValue*z)) =
    _ - _
  rw [reverseTime,reverseTime,normalizeValue,← h₁]
  have := cv_nonzero
  field_simp
  linear_combination h₂

end LeanLibrary.EscapePaths
