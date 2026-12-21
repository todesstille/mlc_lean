module

public import LeanLibrary.ComplexDynamics.EscapePaths.HighCone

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


theorem tilt_step (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/8)
    (ht : |w.re| ≤ L + 4*ρ*|w.im|) (hu : ‖u-w‖ ≤ 4*ρ*|w.im|) :
    |w.im| ≤ 2*|u.im| ∧ |u.im| ≤ 2*|w.im| ∧ |u.re| ≤ L + 16*ρ*|u.im| := by
  have hx := (abs_re_le_norm _).trans hu
  have hy := (abs_im_le_norm _).trans hu
  rw [sub_re] at hx
  rw [sub_im] at hy
  have h₁ := (abs_abs_sub_abs_le_abs_sub u.im w.im).trans hy
  have h₂ := (abs_abs_sub_abs_le_abs_sub u.re w.re).trans hx
  have h₃ : 4*ρ*|w.im| ≤ |w.im|/2 := by nlinarith [abs_nonneg w.im]
  have hw : |w.im| ≤ 2*|u.im| := by linarith [(abs_le.mp h₁).1]
  refine ⟨hw,by linarith [(abs_le.mp h₁).2,abs_nonneg w.im],?_⟩
  linarith [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left hw hρ]

/-- A slope bound on a single vertical line extends to a cone.
No injectivity on the cone or bound on its height is used. -/
theorem cone_tilt (ha : AnalyticOnNhd ℂ Λ (cone H₀))
    (hf : ∀ w ∈ cone H₀, (Λ w).im < 0)
    (hl : ∀ w ∈ cone H₀, w.re = 2 → |(Λ w).re| ≤ L + 4*ρ*|(Λ w).im|)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/8) (hz : z ∈ steep ρ H₀) :
    |(Λ (axisTwo z)).im| ≤ 2*|(Λ z).im| ∧ |(Λ z).re| ≤ L + 16*ρ*|(Λ z).im| := by
  have hc := cone_disk hz.1
  have he := steep_disk (show ρ ≤ 1 by linarith) hz
  have h₀ := hc (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp he)))
  have ht := halfplane_change (ha.mono hc) (fun _ hw => hf _ (hc hw)) he
    (by rw [axisTwo_dist]; exact hz.2.le : dist z (axisTwo z) ≤ ρ*(|z.im|/128))
    (by linarith)
  have hu := tilt_step hρ hr (hl _ h₀ (axisTwo_re _)) ht
  exact ⟨hu.1,hu.2.2⟩

end LeanLibrary.EscapePaths
