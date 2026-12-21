module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhaseLoss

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

def Stage.localAction (u : Stage o d) : ℂ × ℂ → ℂ := uncurry u.localMap

local notation "samples" => fun t z : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 (t,z))

theorem Stage.local_range (hf : Divergent (fun n => (f₀ n).toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ p in samples t z, (f₀ p.1).Room ∧ p.2.1 ∈ ball (0:ℂ) (f₀ p.1).width ∧
      p.2.2 ∈ ball (0:ℂ) (27/8) := by
  have ht : (t,z) ∈ ball (0:ℂ) (‖t‖+1) ×ˢ ball (0:ℂ) (27/8) :=
    ⟨mem_ball_zero_iff.mpr (by linarith),hz⟩
  filter_upwards [tendsto_fst.eventually (Stage.room hf),
    tendsto_fst.eventually ((Stage.growing hf).eventually (eventually_ge_atTop (‖t‖+1))),
    tendsto_snd.eventually ((isOpen_ball.prod isOpen_ball).eventually_mem ht)]
      with p hp hu hv using ⟨hp,ball_subset_ball hu hv.1,hv.2⟩

theorem Stage.valid_reads (hf : Divergent (fun n => (f₀ n).toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ p in samples t z, p.2.2 ∈ (f₀ p.1).escapingSet p.2.1 ↔
      (f₀ p.1).localAction p.2 ∈ (f₀ p.1).escapingSet p.2.1 := by
  filter_upwards [Stage.local_range hf t hz] with p hp
  have h := hp.1.valid hp.2.1
  exact h.local_read (h.disk (mem_ball_zero_iff.mp hp.2.2))

theorem Stage.independent (hf : Divergent (fun n => (f₀ n).toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun p : ℕ × ℂ × ℂ =>
      (f₀ p.1).localAction p.2 / turn p.2.1 - (f₀ p.1).localMap 0 p.2.2) (samples t z) (𝓝 0) := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1) (samples t z) (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hq : Tendsto (fun p : ℕ × ℂ × ℂ => |((f₀ p.1).digit:ℝ)|) (samples t z) atTop := by
    simp only [Stage.absolute]
    exact (tendsto_natCast_atTop_atTop.comp (hf d le_rfl)).comp tendsto_fst
  apply squeeze_zero_norm' _ (((tendsto_const_nhds (x := (34992:ℝ))).mul ht.norm).div_atTop hq)
  filter_upwards [Stage.local_range hf t hz] with p hp using
    hp.1.normalized hp.2.1 (mem_ball_zero_iff.mp hp.2.2)

theorem Stage.family_of_zero (hf : Divergent (fun n => (f₀ n).toFrame))
    (h : ∀ z ∈ ball (0:ℂ) (27/8), Tendsto (fun p : ℕ × ℂ => (f₀ p.1).localMap 0 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    Family F (ball 0 (27/8)) (fun n => (f₀ n).localAction) := by
  constructor
  · intro t z hz
    filter_upwards [Stage.local_range hf t hz] with p hp using hp.1.local_analytic p.2 hp.2
  intro t z hz
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1) (samples t z) (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hv : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (samples t z) (𝓝 z) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have hs := (h z hz).comp (tendsto_fst.prodMk hv)
  have he := ((turn_deriv t).continuousAt.tendsto.comp ht).mul
    ((Stage.independent hf t hz).add hs)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with p
  dsimp only [comp_apply,uncurry]
  rw [sub_add_cancel,mul_div_cancel₀ _ (show turn p.2.1 ≠ 0 from Complex.exp_ne_zero _)]

end LeanLibrary.EscapePaths
