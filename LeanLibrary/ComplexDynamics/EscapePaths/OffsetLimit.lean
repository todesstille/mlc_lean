module

public import LeanLibrary.ComplexDynamics.EscapePaths.ChildLoop

public import LeanLibrary.ComplexDynamics.EscapePaths.StageOffset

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


theorem Stage.eventually_room (hf : Divergent (fun n => (f₀ n).toFrame)) (a : ℂ) :
    ∀ᶠ p in nearby a, (f₀ p.1).Room ∧ p.2 ∈ ball (0:ℂ) (f₀ p.1).width := by
  filter_upwards [tendsto_fst.eventually (Stage.room hf),
    tendsto_fst.eventually ((Stage.growing hf).eventually (eventually_gt_atTop (‖a‖+1))),
    tendsto_snd.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith) |>
      continuous_norm.continuousAt.preimage_mem_nhds)] with p hp hv hz
  exact ⟨hp,mem_ball_zero_iff.mpr (lt_trans (show ‖p.2‖ < ‖a‖+1 from hz) hv)⟩

theorem Stage.offset_limit (hf : Divergent (fun n => (f₀ n).toFrame))
    (ht : Tendsto (fun n => (f₀ n).offset 0) atTop (𝓝 c)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (f₀ p.1).offset p.2) (nearby a) (𝓝 c) := by
  have hw := (Stage.growing hf).comp (tendsto_fst (g := 𝓝 a))
  have hs := ((tendsto_const_nhds (x := 4*lossR o.radius)).div_atTop hw).mul
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 a)).norm
  rw [zero_mul] at hs
  have he : Tendsto (fun p : ℕ × ℂ => (f₀ p.1).offset p.2 - (f₀ p.1).offset 0)
      (nearby a) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [Stage.eventually_room hf a] with p hp
    rw [← dist_eq_norm]; exact hp.1.loss hp.2
  simpa only [zero_add,comp_def,sub_add_cancel] using he.add (ht.comp tendsto_fst)

theorem Stage.extract_offset (hf : Divergent (fun n => (f₀ n).toFrame)) :
    ∃ c : ℂ, ‖c‖ ≤ 2*lossR o.radius ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : ℂ, Tendsto (fun p : ℕ × ℂ => (f₀ (φ p.1)).offset p.2) (nearby a) (𝓝 c) := by
  have hv : ∀ᶠ n in atTop, (f₀ n).offset 0 ∈ closedBall (0:ℂ) (2*lossR o.radius) :=
    (Stage.room hf).mono fun _ hn => mem_closedBall_zero_iff.mpr (hn.pair (mem_ball_self hn.1)).2
  obtain ⟨c,hc,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hv.frequently
  exact ⟨c,mem_closedBall_zero_iff.mp hc,φ,hφ,
    Stage.offset_limit (f₀ := f₀ ∘ φ) (hf.along hφ.tendsto_atTop) ht⟩

end LeanLibrary.EscapePaths
