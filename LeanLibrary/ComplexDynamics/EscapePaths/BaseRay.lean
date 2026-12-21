module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginPassage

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

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


/-- The outgoing real ray in the normalized quadratic plane. -/
def baseRay : Set ℂ := {z | ∃ x : ℝ, 0 < x ∧ z = -(x:ℂ)}

theorem base_coefficient : normalizedCoeff Qzero = -(1/4) := by
  rw [normalizedCoeff,QuadraticDisplacement.quadratic_slope,criticalValue]
  have hd := ((hasDerivAt_id' (0:ℂ)).const_mul (27/16)).const_add 1
  rw [hd.deriv]
  norm_num

theorem base_forward (x : ℝ) : Q₀ (-(x:ℂ)) = -((x+x^2/4:ℝ):ℂ) := by
  rw [base_formula]
  push_cast
  ring

theorem base_ray_growth {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∃ y : ℝ, x + k * (x^2/4) ≤ y ∧ Q₀^[k] (-(x:ℂ)) = -(y:ℂ) := by
  induction k with
  | zero => exact ⟨x,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨y+y^2/4,?_,by rw [iterate_succ_apply',he,base_forward]⟩
    have hu : x ≤ y := le_trans (le_add_of_nonneg_right (by positivity)) hy
    push_cast
    nlinarith [sq_le_sq₀ hx.le (hx.le.trans hu) |>.mpr hu]

theorem base_ray_large (hz : z ∈ baseRay) :
    Tendsto (fun n : ℕ => ‖Q₀^[n] z‖) atTop atTop := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hh : Tendsto (fun n : ℕ => x + n * (x^2/4)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  apply tendsto_atTop_mono _ hh
  intro n
  obtain ⟨y,hy,he⟩ := base_ray_growth hx n
  rw [he,norm_neg,norm_real,Real.norm_eq_abs]
  exact hy.trans (le_abs_self _)

theorem base_ray_external (hz : z ∈ baseRay) : z ∈ baseExterior 0 0 := by
  obtain ⟨C,hC⟩ := (ExteriorLogarithm.filled_compact (param 0)).isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := ((base_ray_large hz).eventually (eventually_gt_atTop (4*C+2))).exists
  have he (n : ℕ) : z ∈ baseExterior 0 0 ↔ Q₀^[n] z ∈ baseExterior 0 0 := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih]
      simpa only [baseAction,turn_jet.2.1,one_mul] using base_test 0 0 (Q₀^[n] z)
  apply (he k).mpr
  change ExternalPotential.potential (param 0) (affine 0 (scaled 0 (Q₀^[k] z))) ≠ 0
  intro h
  have h₁ := hC _ (ExternalPotential.potential_zero.mp h)
  have heq (u : ℂ) : affine 0 (scaled 0 u) = (1/2:ℂ)-u/4 := by
    rw [affine,scale,scaled,turn_jet.2.1,criticalValue]
    ring
  rw [heq] at h₁
  have ht := norm_sub_norm_le ((Q₀^[k] z)/4) (1/2:ℂ)
  rw [norm_sub_rev,norm_div,norm_div] at ht
  norm_num at ht
  linarith

end LeanLibrary.EscapePaths
