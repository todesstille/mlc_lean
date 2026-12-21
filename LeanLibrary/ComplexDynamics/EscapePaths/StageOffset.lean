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


/-- The actual displacement in the logarithm on the outgoing side.
The term with the integer digit cancels before passing to the limit. -/
def Stage.offset (f : Stage o d) (t : ℂ) := (f.angle t)⁻¹ + f.digit - t

theorem Stage.Room.pair (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) :
    u₀.angle t ≠ 0 ∧ ‖u₀.offset t‖ ≤ 2*lossR o.radius := by
  have hn : (u₀.digit:ℂ)-t ≠ 0 := by
    intro he
    have hu := mem_ball_zero_iff.mp ht
    rw [← sub_eq_zero.mp he,norm_intCast] at hu
    unfold width at hu
    linarith [abs_nonneg (u₀.digit:ℝ)]
  obtain ⟨ha,hb⟩ := reciprocal_pair u₀.control.model.inverse (h.valid ht).last_mem
    (by rw [Stage.window_eq]; exact inv_ne_zero hn)
  refine ⟨ha,?_⟩
  rw [Stage.offset,add_sub_assoc]
  have he : (u₀.digit:ℂ)-t = (u₀.last t)⁻¹ := by rw [Stage.window_eq,inv_inv]
  rw [he]
  exact hb

theorem Stage.Room.offset (h : u₀.Room) :
    AnalyticOnNhd ℂ u₀.offset (ball 0 u₀.width) :=
  fun _ ht => (((h.angle _ ht).inv (h.pair ht).1).fun_add analyticAt_const).fun_sub analyticAt_id

theorem Stage.Room.loss (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) :
    dist (u₀.offset t) (u₀.offset 0) ≤ 4*lossR o.radius/u₀.width*‖t‖ := by
  have hm : MapsTo u₀.offset (ball 0 u₀.width) (closedBall (u₀.offset 0) (4*lossR o.radius)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [(h.pair hw).2,(h.pair (mem_ball_self h.1)).2])
  simpa only [dist_zero_right] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball h.offset.differentiableOn hm ht

end LeanLibrary.EscapePaths
