module

public import LeanLibrary.ComplexDynamics.EscapePaths.SlantedLogs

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


def displaced (r : ℝ) (z : ℂ) : ℂ := ↑r+z.im*I

theorem displaced_re (r : ℝ) (z : ℂ) : (displaced r z).re = r := by simp [displaced]
theorem displaced_im (r : ℝ) (z : ℂ) : (displaced r z).im = z.im := by simp [displaced]

theorem displaced_steep (hk : 0 < κ₀) (r H₀ : ℝ) :
    ∃ B > 0, ∀ z : ℂ, B < |z.im| → displaced r z ∈ steep κ₀ H₀ := by
  obtain ⟨B,hB⟩ := exists_gt (max (2*(H₀+200)) (128*|r-2|/κ₀))
  have hh := (le_max_right _ _).trans_lt hB
  refine ⟨B,lt_of_le_of_lt (by positivity) hh,fun z hz => ?_⟩
  simp only [steep,mem_ofPred_eq,displaced_re,displaced_im]
  exact ⟨((le_max_left _ _).trans_lt hB).trans hz,by
    linarith [(div_lt_iff₀ hk).mp (hh.trans hz)]⟩

theorem target_below (ht : ‖target z‖ < Real.exp (2*Real.pi*(-r))) : z.im < -r := by
  rw [target_norm,Real.exp_lt_exp] at ht
  exact lt_of_mul_lt_mul_left ht (by positivity)

/-- Decay anywhere in the cone follows from decay on a single vertical
slice in the strip. The slice may be arbitrarily far from the spine. -/
theorem SlantedLogs.deep (h : SlantedLogs U X Λ Z R H₀ ρ L)
    (hX : SignedCone F a U X R H₀) (hρ : ρ ≤ κ₀) (hk : κ₀ ≤ 1/8)
    (hz : z ∈ steep κ₀ H₀) (hw : w ∈ steep κ₀ H₀) (he : w.im = z.im)
    (hb : w ∈ band R) (hu : ‖U w / criticalValue‖ < Real.exp (2*Real.pi*(-(4*r)))) :
    (Z z).im < -r := by
  have hc := steep_subset (H₀ := H₀) (show κ₀ ≤ 1 by linarith)
  rw [← band_target h.marked hb,← h.band_eq hX (hc hw) hb] at hu
  have hd := h.compare hX hρ hk hz hw he
  rw [abs_of_neg (h.negative hX (hc hz)),abs_of_neg (h.negative hX (hc hw))] at hd
  linarith [target_below hu]

end LeanLibrary.EscapePaths
