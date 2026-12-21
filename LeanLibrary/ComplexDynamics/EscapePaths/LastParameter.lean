module

public import LeanLibrary.ComplexDynamics.EscapePaths.Stages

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

/-- Control at the last rotation is local on the *whole* phase plane.
There is no small-disk condition on t. -/
structure Stage.Valid (f : Stage o d) (t : ℂ) : Prop where
  last_mem : f.last t ∈ ball (0:ℂ) (targetR o.radius)
  small : f.angle t ∈ ball (0:ℂ) (o.radius/2)
  sector : LiftSeam.sector (f.angle t)
  output : -LocatedReturn.angle (f.family (f.angle t)) (f.angle t) (-1) = t-f.digit

theorem Stage.Valid.turn_eq (h : u₀.Valid t) :
    turn (-LocatedReturn.angle (u₀.family (u₀.angle t)) (u₀.angle t) (-1)) = turn t := by
  rw [h.output,sub_eq_add_neg,← Int.cast_neg,turn_add_int]

theorem Stage.input (f : Stage o d) (h : ‖t‖ ≤ L)
    (ht : L+1/targetR o.radius < |(f.digit:ℝ)|)
    (hb : 2*(L+2*lossR o.radius) < |(f.digit:ℝ)|) :
    f.Valid t ∧ ‖(f.angle t)⁻¹ + f.digit‖ ≤ L+2*lossR o.radius := by
  have hp := target_pos o.valid.radius.pos
  have hn := norm_sub_norm_le (f.digit:ℂ) t
  rw [norm_intCast] at hn
  have hh : (targetR o.radius)⁻¹ < ‖(f.digit:ℂ)-t‖ := by rw [← one_div]; linarith
  have hv := norm_pos_iff.mp ((inv_pos.mpr hp).trans hh)
  have he : f.last t ∈ ball (0:ℂ) (targetR o.radius) := by
    rw [mem_ball_zero_iff,f.window_eq,norm_inv,← inv_inv (targetR o.radius)]
    exact inv_strictAnti₀ (inv_pos.mpr hp) hh
  have h₀ : f.last t ≠ 0 := by rw [f.window_eq]; exact inv_ne_zero hv
  obtain ⟨ha,hne,hu⟩ := last_angle f.control.model he h₀
    (show ‖(f.digit:ℂ)-(f.last t)⁻¹‖ ≤ L by rw [f.window_eq,inv_inv,sub_sub_cancel];exact h)
  refine ⟨⟨he,ha,(cone hne hu hb).1,?_⟩,hu⟩
  have hg := f.control.model.inverse.right he
  change beta (f.family (f.angle t)) (f.angle t) = _ at hg
  rw [LocatedReturn.angle,ite_eq_right (show (-1:ℂ) ≠ 1 by norm_num),hg,f.window_eq,inv_inv,neg_sub]

theorem Stage.parameters (hf : Divergent (fun n => (f₀ n).toFrame)) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℂ, ‖t‖ ≤ L →
      (f₀ n).Valid t ∧ ‖((f₀ n).angle t)⁻¹ + (f₀ n).digit‖ ≤ L+2*lossR o.radius := by
  have hq : Tendsto (fun n => |((f₀ n).digit:ℝ)|) atTop atTop := by
    simp only [Stage.absolute]
    exact tendsto_natCast_atTop_atTop.comp (hf d le_rfl)
  filter_upwards [hq.eventually (eventually_gt_atTop (L+1/targetR o.radius)),
    hq.eventually (eventually_gt_atTop (2*(L+2*lossR o.radius)))] with n h₁ h₂ t ht
  exact (f₀ n).input ht h₁ h₂

end LeanLibrary.EscapePaths
