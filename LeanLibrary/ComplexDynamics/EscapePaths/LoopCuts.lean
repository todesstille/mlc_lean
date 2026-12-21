module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopClock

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


def entryTime (C : ℕ → J → ℂ → ℂ) (j : ℤ) (n : ℕ) (x : ℝ) (z : ℂ) :=
  loopFamily C n x z + z + j

def exitTime (C : ℕ → J → ℂ → ℂ) (B : ℕ → ℂ → ℂ) (i : ℕ) (n : ℕ) (x : ℝ) (z : ℂ) :=
  loopFamily C n (-x) z - B n z - i

def stripLength (Dₙ : ℕ → ℕ) (j : ℤ) (i : ℕ) (n : ℕ) : ℝ :=
  Dₙ n - j - i

theorem entryTime_target (C : ℕ → J → ℂ → ℂ) (j : ℤ) (n : ℕ) (x : ℝ) (z : ℂ) :
    turn z * target (entryTime C j n x z) = target (C n (tick x) z) := by
  rw [entryTime,target_shift,loopFamily,loopClock_floor,add_right_comm _ _ z,target_shift]
  unfold target turn
  rw [← Complex.exp_add,← mul_add,show z + -(C n (tick x) z + z) = -C n (tick x) z by ring]

theorem entryTime_zero (C : ℕ → J → ℂ → ℂ) (j : ℤ) (n : ℕ) (z : ℂ) :
    entryTime C j n 0 z = C n 0 z + z + j := by simp [entryTime,loopFamily]

theorem exitTime_zero (C : ℕ → J → ℂ → ℂ) (B : ℕ → ℂ → ℂ) (i n : ℕ) (z : ℂ) :
    exitTime C B i n 0 z = C n 0 z - B n z - i := by simp [exitTime,loopFamily]

def FlightClock (Dₙ : ℕ → ℕ) (B B₁ : ℕ → ℂ → ℂ) :=
  ∀ a : ℂ, ∀ᶠ p in nearby a, B p.1 p.2 = Dₙ p.1 + (B₁ p.1 p.2 + p.2)

theorem entryTime_last (hh : B n z = Dₙ n + (B₁ n z + z))
    (C : ℕ → J → ℂ → ℂ) (j : ℤ) (i : ℕ) (x : ℝ) :
    entryTime C j n (stripLength Dₙ j i n - x) z = exitTime C B₁ i n x z + B n z := by
  have he : stripLength Dₙ j i n - x = -x + (((Dₙ n:ℤ)-j-i:ℤ):ℝ) := by
    unfold stripLength
    push_cast
    ring
  rw [he,entryTime,loopFamily,loopClock_add,exitTime,loopFamily,hh]
  push_cast
  ring

theorem stripLength_top (h : Tendsto Dₙ atTop atTop) (j : ℤ) (i : ℕ) :
    Tendsto (stripLength Dₙ j i) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  filter_upwards [(tendsto_natCast_atTop_atTop.comp h).eventually
    (eventually_ge_atTop (r+(i:ℝ)+j))] with n hn
  exact le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr hn)

end LeanLibrary.EscapePaths
