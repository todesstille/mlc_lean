module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualWindow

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

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}

open LeanLibrary.ConicalChart
variable {ρ κ₀ : ℝ} {Λ : ℂ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel LeanLibrary.ChildLift
open LeanLibrary.ReflectedChild
variable {X₀ : ℂ → ℂ}

open LeanLibrary.PhysicalFlight LeanLibrary.FixedPointSplitting
variable {F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {R₁ : ℂ → ℝ}
variable {P₂ P₃ : ℂ × ℂ → ℂ}

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}


structure Gate (Uₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) (Rₙ : ℕ → ℂ → ℝ)
    (E E₁ : ℕ → ℂ → Set ℂ) (s v : ℂ) (H₀ ρ L : ℝ) : Prop where
  phase : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 0)
  hol : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2
  anchor : ∀ a, Tendsto (fun p : ℕ × ℂ => Wₙ p.1 (p.2,1)) (nearby a) (𝓝 v)
  window : ∀ a, ∀ᶠ p in nearby a,
    WindowLogs (frozen Uₙ p.1 p.2) (Wₙ p.1) (Zₙ p.1) p.2 (B p.1 p.2) s
      (E p.1 (B p.1 p.2)) (E₁ p.1 p.2) (Rₙ p.1 p.2) H₀ ρ L

theorem logClock_pin (U₁ Λ₁ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (t : ℂ) :
    logClock U₁ Λ₁ Λ₁ A (t,1) = A (U₁ t 2/criticalValue) := by
  simp only [logClock,comp_apply,resetLog,logMove,tickNext,one_add_one_eq_two]
  ring

theorem gated_pin (hv : v ≠ 0)
    (hp : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 0))
    (hf : ∀ a, Tendsto (fun p : ℕ × ℂ =>
      turn (B p.1 p.2)*Xₙ p.1 p.2 2/criticalValue) (nearby a) (𝓝 v)) :
    ∃ A r, target (A v) = v ∧ ∀ a,
      Tendsto (fun p : ℕ × ℂ => A (Xₙ p.1 p.2 2/criticalValue)) (nearby a) (𝓝 (A v)) ∧
      ∀ᶠ p in nearby a, let y := Xₙ p.1 p.2 2/criticalValue
        AnalyticAt ℂ A y ∧ target (A y) = y ∧ ‖A y‖ ≤ r := by
  obtain ⟨A,R,hA⟩ := local_log hv
  have hm := mem_closedBall_self (x := v) hA.pos.le
  refine ⟨A,‖A v‖+1,hA.right _ hm,fun a => ?_⟩
  have ht := (turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp (hp a)
  have he := (hf a).div ht (show turn 0 ≠ 0 from Complex.exp_ne_zero _)
  rw [turn_jet.2.1,div_one] at he
  have hh : Tendsto (fun p : ℕ × ℂ => Xₙ p.1 p.2 2/criticalValue) (nearby a) (𝓝 v) := by
    refine he.congr' (Eventually.of_forall fun p => ?_)
    simp only [Pi.div_apply,comp_apply,uncurry,mul_div_assoc,mul_div_cancel_left₀ _
      (show turn (B p.1 p.2) ≠ 0 from Complex.exp_ne_zero _)]
  have hh' := (hA.hol _ hm).continuousAt.tendsto.comp hh
  refine ⟨hh',?_⟩
  filter_upwards [hh.eventually (closedBall_mem_nhds _ hA.pos),
    hh'.norm.eventually (gt_mem_nhds (lt_add_one ‖A v‖))] with p hx hp'
  exact ⟨hA.hol _ hx,hA.right _ hx,hp'.le⟩

end LeanLibrary.EscapePaths
