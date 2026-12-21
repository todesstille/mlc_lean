module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeTilt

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


def cheek (s : ℂ) (H₀ : ℝ) : Set ℂ := {z | H₀+32*(|z.re|+4) < (s*z).im}

theorem cheek_open (s : ℂ) (H₀ : ℝ) : IsOpen (cheek s H₀) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem cheek_convex (s : ℂ) (H₀ : ℝ) : Convex ℝ (cheek s H₀) := by
  intro u hu v hv α β ha hb he
  change H₀+32*(|u.re|+4) < (s*u).im at hu
  change H₀+32*(|v.re|+4) < (s*v).im at hv
  change H₀+32*(|(α • u + β • v).re|+4) < (s*(α • u + β • v)).im
  rw [mul_add s,mul_smul_comm,mul_smul_comm,add_im,smul_im,smul_im,add_re,smul_re,smul_re]
  simp only [smul_eq_mul]
  have hx := abs_add_le (α*u.re) (β*v.re)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at hx
  have ht := congrArg (fun x : ℝ => x*H₀) he
  change (α+β)*H₀ = 1*H₀ at ht
  rcases ha.eq_or_lt with h|h
  · subst α
    simp at he
    subst β
    simpa using hv
  nlinarith [mul_lt_mul_of_pos_left hu h, mul_le_mul_of_nonneg_left hv.le hb]

theorem cheek_cover (H₀ : ℝ) : cone H₀ = cheek 1 H₀ ∪ cheek (-1) H₀ := by
  ext1 z
  simp [ConicalChart.cone,cheek,lt_abs]

theorem cheek_disjoint (hh : 0 ≤ H₀) : Disjoint (cheek 1 H₀) (cheek (-1) H₀) := by
  rw [Set.disjoint_left]
  intro z hz h
  simp only [cheek,mem_ofPred_eq,one_mul,neg_mul,neg_im] at hz h
  linarith [abs_nonneg z.re]

def spine : Set ℂ := {z | z.re = 2}

theorem spine_convex : Convex ℝ spine :=
  convex_hyperplane reLm.isLinear _

theorem cheek_axis (hz : z ∈ cheek s H₀) (hs : s = 1 ∨ s = -1)
    (hu : 2*(H₀+200) < |z.im|) (hh : 0 ≤ H₀) : axisTwo z ∈ cheek s H₀ := by
  rcases hs with rfl|rfl <;>
    simp only [cheek,mem_ofPred_eq,one_mul,neg_mul,neg_im,axisTwo_re,axisTwo_im,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hz ⊢ <;>
    rcases lt_abs.mp hu with h|h <;> linarith [abs_nonneg z.re]

end LeanLibrary.EscapePaths
