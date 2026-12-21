module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeDecay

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


/-- The factor 4096 is independent of all rotation numerators, widths
and heights. It is spent only once for each level traversed. -/
def aperture (r : ℝ) : ℝ := r/4096

theorem aperture_pos (hr : 0 < r) : 0 < aperture r := by unfold aperture; positivity

theorem nested_threshold (hr : 0 < r) (H₀ L : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (j : ℤ) (M : ℝ) :
    ∃ B > 0, ∀ z : ℂ, z.im < -B → |z.re| ≤ L + 16*aperture r*|z.im| →
      s*z+j ∈ steep r H₀ ∧ M < |(s*z+j).im| := by
  obtain ⟨B,hB⟩ := exists_gt (max (max (2*(H₀+200)) M)
    (max 0 (256*(L+|(j:ℝ)-2|)/r)))
  have hp := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hB)
  refine ⟨B,hp,fun z hz hl => ?_⟩
  have he : |(s*z+j).im| = |z.im| := by rcases hs with rfl|rfl <;> simp
  have hb : B < |z.im| := by linarith [neg_le_abs z.im]
  have hw := (le_max_left _ _).trans_lt (hB.trans hb)
  have hc := (div_lt_iff₀ hr).mp
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hB.trans hb)))
  have hx : |(s*z+j).re-2| ≤ |z.re|+|(j:ℝ)-2| := by
    rw [add_re,intCast_re,add_sub_assoc]
    simpa only [show |(s*z).re| = |z.re| by rcases hs with rfl|rfl <;> simp]
      using abs_add_le (s*z).re ((j:ℝ)-2)
  simp only [steep,mem_ofPred_eq,he]
  refine ⟨⟨(le_max_left _ _).trans_lt hw,?_⟩,(le_max_right _ _).trans_lt hw⟩
  unfold aperture at hl
  linarith


theorem step_threshold (hr : 0 < r) (hu : r ≤ 1) (H₀ L : ℝ)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (j : ℤ) (M : ℝ) :
    ∃ B > 0, ∀ {F U X Λ Z : ℂ → ℂ} {a : ℂ} {R H ρ : ℝ},
      SignedCone F a U X R H → SlantedLogs U X Λ Z R H ρ L → ρ ≤ aperture r →
      (∀ z ∈ band R, ‖U z / criticalValue‖ < Real.exp (2*Real.pi*(-B)) →
        s*Λ z+j ∈ steep r H₀ ∧ M < |(s*Λ z+j).im|) ∧
      (∀ z ∈ steep (aperture r) H, ∀ w ∈ steep (aperture r) H, w.im = z.im →
        w ∈ band R → ‖U w / criticalValue‖ < Real.exp (2*Real.pi*(-(4*B))) →
        s*Z z+j ∈ steep r H₀ ∧ M < |(s*Z z+j).im|) := by
  obtain ⟨B,hB,hb⟩ := nested_threshold hr H₀ L s hs j M
  refine ⟨B,hB,?_⟩
  intro F U X Λ Z a R H ρ hX h hρ
  have hk : aperture r ≤ 1/8 := by unfold aperture; linarith
  constructor
  · intro z hz hc
    rw [← band_target h.marked hz] at hc
    have hh := h.slope _ hz
    exact hb _ (target_below hc) (hh.trans (by
      have := h.positive
      gcongr; linarith))
  intro z hz w hw he hd he'
  exact hb _ (h.deep hX hρ hk hz hw he hd he') (h.tilt hX hρ hk hz).2

end LeanLibrary.EscapePaths
