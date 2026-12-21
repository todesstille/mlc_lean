module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalFamily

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

def normalizeValue (h : ℂ → ℂ) (z : ℂ) : ℂ := h (criticalValue * z) / criticalValue

theorem Stage.local_limit (hf : Divergent (fun n => (f₀ n).toFrame)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ) (S : Set ℂ), StrictMono φ ∧ Based g S ∧
      (∀ z ∈ S, AnalyticMotion.Moves (fun n => (f₀ (φ n)).baseMap 0) g z) ∧
      Family (normalizeValue g) (ball 0 (27/8)) (fun n => (f₀ (φ n)).localAction) := by
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop (Stage.room hf).frequently
  have hb (n) := ((hp n).valid (mem_ball_self (hp n).1)).based
  obtain ⟨φ,g,S,M,hφ,hg,h⟩ := BaseLimit.subsequence
    (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ))) hb
  have hm (z) (hz : z ∈ S) :
      AnalyticMotion.Moves (fun n => (f₀ ((ψ ∘ φ) n)).baseMap 0) g z := by
    have he (f : ℂ → ℂ) : twist f 1 = f := by ext z : 1; simp [twist]
    simpa only [turn_jet.2.1,he,comp_apply] using SourceMotion.moving_map h hz
  have hi := hψ.comp hφ
  refine ⟨ψ ∘ φ,g,S,hi,hg,hm,?_⟩
  apply Stage.family_of_zero (f₀ := f₀ ∘ (ψ ∘ φ)) (hf.along hi.tendsto_atTop)
  intro z hz
  have hx := (hm _ (hg.contains (scale_small (mem_ball_zero_iff.mp hz)))).limit
  have hh : Tendsto (fun p : ℕ × ℂ => (p.1,criticalValue*p.2)) (atTop ×ˢ 𝓝 z)
      (AnalyticMotion.along (criticalValue*z)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.mul tendsto_snd)
  unfold AnalyticMotion.Joint at hx
  simpa only [localMap,turn_jet.2.1,one_mul,normalizeValue,comp_def] using
    (hx.comp hh).div_const criticalValue

end LeanLibrary.EscapePaths
