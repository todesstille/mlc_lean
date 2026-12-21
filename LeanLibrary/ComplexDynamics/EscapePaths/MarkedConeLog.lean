module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeSupply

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


theorem in_panel_two (hr : 4 ≤ R) : spine ⊆ band R := by
  intro z hz
  change z.re = 2 at hz
  exact ⟨show 1 ≤ z.re by linarith,by linarith⟩

theorem cone_entry (hz : z ∈ cone H₀ ∩ spine) : z ∈ LocalShift.entry H₀ := by
  obtain ⟨hz,hx⟩ := hz
  change z.re = 2 at hx
  change H₀ + 32*(|z.re|+4) < |z.im| at hz
  exact ⟨by linarith,by linarith,by linarith [abs_nonneg z.re]⟩

theorem SignedCone.tiny (h : SignedCone F a U X R H₀) (hz : z ∈ cone H₀) :
    ‖X z / criticalValue‖ < 1 := by
  obtain ⟨k,hl,hr⟩ := cut z
  have hh := (h.shift z hz k (in_entry hz hl hr)).left
  rw [FixedPointSplitting.localDisk,mem_ball_zero_iff,QuantitativeInverse.radius] at hh
  rw [norm_div,div_lt_one (by norm_num [criticalValue])]
  norm_num [criticalValue]
  linarith

theorem band_target (h : Lift (-1) (band R) U Λ) (hz : z ∈ band R) :
    target (Λ z) = U z / criticalValue := by
  simpa [target,turn,ChildLift.factor] using ChildLift.scale h hz

/-- Two lifts with common normalization on the spine. -/
structure PanelLogs (U X Λ Z : ℂ → ℂ) (R H₀ : ℝ) : Prop where
  marked : Lift (-1) (band R) U Λ
  lifted : FixedLog (fun z => X z/criticalValue) Z (cone H₀)
  aligned : EqOn Z Λ (cone H₀ ∩ spine)

theorem SignedCone.logarithms (h : SignedCone F a U X R H₀) (hh : 0 ≤ H₀) :
    ∃ Λ Z, PanelLogs U X Λ Z R H₀ := by
  obtain ⟨Λ,hΛ⟩ := h.lifts (-1) (.inr rfl)
  have hc := in_panel_two h.width
  have hn : criticalValue ≠ 0 := by norm_num [criticalValue]
  obtain ⟨Z,hZ,he⟩ := cone_log (F := fun z => X z/criticalValue) hh
    (fun z hz => (h.hol z hz).div_const) (fun z hz => div_ne_zero (h.nz _ hz) hn)
    (hΛ.cont.mono hc) (fun z hz => by
      rw [h.match_on (cone_entry hz),band_target hΛ (hc hz.2)])
  exact ⟨_,_,hΛ,hZ,he⟩

theorem PanelLogs.negative (h : PanelLogs U X Λ Z R H₀)
    (hX : SignedCone F a U X R H₀) (hz : z ∈ cone H₀) : (Z z).im < 0 := by
  have hh := hX.tiny hz
  rw [← h.lifted.projects z hz,target_norm,Real.exp_lt_one_iff] at hh
  exact neg_of_mul_neg_right hh (by positivity)

end LeanLibrary.EscapePaths
