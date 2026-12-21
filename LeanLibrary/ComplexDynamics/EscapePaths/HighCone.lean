module

public import LeanLibrary.ComplexDynamics.EscapePaths.HalfPlaneStep

public import LeanLibrary.ComplexDynamics.ConicalChart.Result
public import LeanLibrary.ComplexDynamics.ChildSlope.Result
public import LeanLibrary.ComplexDynamics.UniformChildSlope.Result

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


/-- Measured from the line of real part 2 of the unshifted Fatou chart. -/
def axisTwo (z : ℂ) : ℂ := 2+z.im*I

theorem axisTwo_re (z : ℂ) : (axisTwo z).re = 2 := by simp [axisTwo]

theorem axisTwo_im (z : ℂ) : (axisTwo z).im = z.im := by simp [axisTwo]

theorem axisTwo_dist (z : ℂ) : dist z (axisTwo z) = |z.re-2| := by
  have he : z-axisTwo z = ((z.re-2:ℝ):ℂ) := by
    apply Complex.ext <;> simp [axisTwo_re,axisTwo_im]
  rw [dist_eq_norm,he,norm_real,Real.norm_eq_abs]

theorem cone_disk (hz : 2*(H₀+200) < |z.im|) :
    ball (axisTwo z) (|z.im|/128) ⊆ cone H₀ := by
  intro u hu
  rw [mem_ball,dist_eq_norm] at hu
  have hx := (abs_re_le_norm _).trans_lt hu
  have hy := (abs_im_le_norm _).trans_lt hu
  rw [sub_re,axisTwo_re] at hx
  rw [sub_im,axisTwo_im] at hy
  have h₁ : |u.re| ≤ |u.re-2| + 2 := by
    simpa using abs_add_le (u.re-2) 2
  have h₂ : |z.im| ≤ |u.im-z.im|+|u.im| := by
    simpa [abs_sub_comm] using abs_add_le (z.im-u.im) u.im
  change H₀+32*(|u.re|+4) < |u.im|
  linarith [abs_nonneg z.im]

def steep (ρ H₀ : ℝ) : Set ℂ :=
  {z | 2*(H₀+200) < |z.im| ∧ |z.re-2| < ρ*(|z.im|/128)}

theorem steep_open (ρ H₀ : ℝ) : IsOpen (steep ρ H₀) := by
  change IsOpen ({z : ℂ | 2*(H₀+200) < |z.im|} ∩ {z : ℂ | |z.re-2| < ρ*(|z.im|/128)})
  apply IsOpen.inter
  · exact isOpen_lt continuous_const continuous_im.abs
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem steep_disk (hρ : ρ ≤ 1) (hz : z ∈ steep ρ H₀) :
    z ∈ ball (axisTwo z) (|z.im|/128) := by
  rw [mem_ball,axisTwo_dist]
  exact hz.2.trans_le (mul_le_of_le_one_left (by positivity) hρ)

theorem steep_subset (hρ : ρ ≤ 1) : steep ρ H₀ ⊆ cone H₀ :=
  fun _ hz => cone_disk hz.1 (steep_disk hρ hz)

end LeanLibrary.EscapePaths
