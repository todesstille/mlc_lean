module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageDirection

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}


def Stage.flight (f : Stage o d) (t : ℂ) := f.direction * (f.angle t)⁻¹

theorem Stage.sq (f : Stage o d) : f.direction * f.direction = 1 := by
  rcases f.sign_direction with h|h <;> simp [h]

theorem Stage.flight_eq (f : Stage o d) (t : ℂ) :
    f.flight t = ((f.ang d).den:ℂ) + f.direction * (f.offset t + t) := by
  rw [flight,f.recip,mul_add,← mul_assoc,f.sq,one_mul]

theorem Stage.Room.side (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) :
    (0 < (u₀.angle t).re ∧ u₀.direction = 1) ∨
    ((u₀.angle t).re < 0 ∧ u₀.direction = -1) := by
  have hh := ((u₀.input (mem_ball_zero_iff.mp ht).le h.2.1 h.2.2).2)
  have he := (abs_re_le_norm _).trans hh
  rw [u₀.digit_eq,add_re] at he
  have hp := h.2.2
  rw [u₀.absolute] at hp
  have hn := normSq_pos.mpr (h.pair ht).1
  rcases u₀.sign_direction with hs|hs
  · left; refine ⟨?_,hs⟩
    simp only [hs,neg_mul,one_mul,neg_re,natCast_re,inv_re] at he
    by_contra! hne
    linarith [(abs_le.mp he).1,div_nonpos_of_nonpos_of_nonneg hne hn.le,
      Nat.cast_nonneg (α := ℝ) (u₀.ang d).den]
  · right; refine ⟨?_,hs⟩
    simp only [hs,neg_neg,one_mul,natCast_re,inv_re] at he
    by_contra! hne
    linarith [(abs_le.mp he).2,div_nonneg hne hn.le,
      Nat.cast_nonneg (α := ℝ) (u₀.ang d).den]

theorem Stage.Room.forward (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) :
    (u₀.flight t).re = |(u₀.angle t)⁻¹.re| ∧
      ∀ w, u₀.clock t w = u₀.direction * w := by
  rcases h.side ht with ⟨hp,he⟩|⟨hp,he⟩
  · simp [flight,clock,hp,he,inv_re,abs_of_nonneg (div_nonneg hp.le (normSq_nonneg _))]
  simp [flight,clock,hp.not_gt,he,inv_re,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hp.le (normSq_nonneg _))]

theorem Stage.Room.flight (h : u₀.Room) :
    AnalyticOnNhd ℂ u₀.flight (ball 0 u₀.width) :=
  fun _ ht => analyticAt_const.fun_mul ((h.angle _ ht).inv (h.pair ht).1)

theorem Stage.Room.long (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) :
    u₀.width ≤ (u₀.flight t).re := by
  have hu := (abs_re_le_norm _).trans (u₀.input (mem_ball_zero_iff.mp ht).le h.2.1 h.2.2).2
  rw [add_re,intCast_re] at hu
  rw [(h.forward ht).1]
  have hv := abs_sub ((u₀.angle t)⁻¹.re + (u₀.digit:ℝ)) (u₀.angle t)⁻¹.re
  rw [add_sub_cancel_left] at hv
  linarith [h.2.2,show |(u₀.digit:ℝ)| = 4*u₀.width by rw [Stage.width]; ring,h.1]

end LeanLibrary.EscapePaths
