module

public import LeanLibrary.ComplexDynamics.EscapePaths.OffsetLimit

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


def Stage.direction (f : Stage o d) : ℂ := -((f.ang d).num:ℂ)

theorem Stage.sign_direction (f : Stage o d) :
    f.direction = 1 ∨ f.direction = -1 := by
  rcases f.signed d le_rfl with h|h <;> norm_num [direction,h]

theorem Stage.digit_eq (f : Stage o d) :
    (f.digit:ℂ) = -f.direction * ((f.ang d).den:ℂ) := by
  simp [digit,digitOf,direction]

theorem Stage.recip (f : Stage o d) (t : ℂ) :
    (f.angle t)⁻¹ = f.direction * ((f.ang d).den:ℂ) + (f.offset t + t) := by
  rw [offset,digit_eq]
  ring

theorem StageLimit.orientation (h : StageLimit f₀ g S) (n : ℕ) :
    (f₀ n).direction = (f₀ 0).direction := by
  simp only [Stage.direction]
  rw [show ((f₀ n).ang d).num = ((f₀ 0).ang d).num from h.signs n d le_rfl]

theorem Stage.angle_analytic (hf : Divergent (fun n => (f₀ n).toFrame)) (a : ℂ) :
    ∀ᶠ p in nearby a, AnalyticAt ℂ (f₀ p.1).angle p.2 ∧ AnalyticAt ℂ (f₀ p.1).offset p.2 :=
  (Stage.eventually_room hf a).mono fun _ h => ⟨h.1.angle _ h.2,h.1.offset _ h.2⟩

theorem Stage.angle_zero (hf : Divergent (fun n => (f₀ n).toFrame)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (f₀ p.1).angle p.2) (nearby a) (𝓝 0) := by
  have hw := (Stage.growing hf).comp (tendsto_fst (g := 𝓝 a))
  have hi : Tendsto (fun p : ℕ × ℂ => ‖((f₀ p.1).angle p.2)⁻¹‖) (nearby a) atTop := by
    refine tendsto_atTop_mono' _ ?_ hw
    filter_upwards [Stage.eventually_room hf a] with p hp
    have hh := ((f₀ p.1).input (mem_ball_zero_iff.mp hp.2).le hp.1.2.1 hp.1.2.2).2
    have he := norm_sub_norm_le ((f₀ p.1).digit:ℂ) (-((f₀ p.1).angle p.2)⁻¹)
    rw [sub_neg_eq_add,add_comm,norm_neg,norm_intCast] at he
    have hm := hp.1.2.2
    unfold width at hm hh ⊢
    simp only [comp_apply]; linarith [abs_nonneg ((f₀ p.1).digit:ℝ)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact hi.inv_tendsto_atTop.congr' (Eventually.of_forall fun p => by simp)

end LeanLibrary.EscapePaths
