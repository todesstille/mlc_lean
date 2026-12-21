module

public import LeanLibrary.ComplexDynamics.EscapePaths.InversePropagation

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


def steepSide (η₀ : ℂ) (ρ H₀ : ℝ) :=
  {z : ℂ | 2*(H₀+200) < (η₀*z).im ∧ |z.re-2| < ρ*((η₀*z).im/128)}

theorem steepSide_open (η₀ : ℂ) (ρ H₀ : ℝ) : IsOpen (steepSide η₀ ρ H₀) := by
  change IsOpen ({z : ℂ | 2*(H₀+200) < (η₀*z).im} ∩
    {z : ℂ | |z.re-2| < ρ*((η₀*z).im/128)})
  apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) (by fun_prop)

theorem steepSide_convex (η₀ : ℂ) (ρ H₀ : ℝ) : Convex ℝ (steepSide η₀ ρ H₀) := by
  intro u hu v hv α β ha hb he
  obtain ⟨hl,hu'⟩ := hu
  obtain ⟨hr,hv'⟩ := hv
  rcases ha.eq_or_lt with h|h
  · subst α
    simp at he
    subst β
    simpa using (show v ∈ steepSide η₀ ρ H₀ from ⟨hr,hv'⟩)
  have hl' : 2*(H₀+200) < α*(η₀*u).im + β*(η₀*v).im := by
    linarith [mul_lt_mul_of_pos_left hl h,mul_le_mul_of_nonneg_left hr.le hb,
      congrArg (fun x : ℝ => x*(2*(H₀+200))) he]
  have hx := abs_add_le (α*(u.re-2)) (β*(v.re-2))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,
    show α*(u.re-2)+β*(v.re-2) = α*u.re+β*v.re-2 by linarith] at hx
  simp only [steepSide,mem_ofPred_eq,mul_add η₀,mul_smul_comm,add_im,smul_im,add_re,smul_re,
    smul_eq_mul]
  refine ⟨hl',hx.trans_lt ?_⟩
  linarith [mul_lt_mul_of_pos_left hu' h,mul_le_mul_of_nonneg_left hv'.le hb]

theorem steepSide_deep (hh : 0 ≤ H₀) (hs : η₀ = 1 ∨ η₀ = -1) (hz : z ∈ steepSide η₀ ρ H₀) :
    z ∈ steep ρ H₀ ∧ z ∈ side η₀ H₀ := by
  obtain ⟨h₁,h₂⟩ := hz
  have he : |z.im| = (η₀*z).im := by
    rcases hs with rfl|rfl <;> simp only [neg_mul,one_mul,neg_im] at h₁ ⊢
    · exact abs_of_pos (by linarith)
    exact abs_of_neg (by linarith)
  refine ⟨?_,show H₀ < _ from by linarith⟩
  simp only [steep,mem_ofPred_eq,he]
  exact ⟨h₁,h₂⟩

theorem steepSide_iff (hs : η₀ = 1 ∨ η₀ = -1) (hz : z ∈ side η₀ 0) :
    z ∈ steepSide η₀ ρ H₀ ↔ z ∈ steep ρ H₀ := by
  have he := (abs_of_pos (show 0 < (η₀*z).im from hz)).symm
  have he' : (η₀*z).im = |z.im| := he.trans (by rcases hs with rfl|rfl <;> simp)
  simp only [steepSide,steep,mem_ofPred_eq,he']

end LeanLibrary.EscapePaths
