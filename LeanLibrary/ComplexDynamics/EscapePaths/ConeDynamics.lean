module

public import LeanLibrary.ComplexDynamics.EscapePaths.NestedCone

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


def tiltedMap (F₀ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (t : ℂ) := twist (F₀ t) (turn (A t))

def LocalSheet (F₀ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (S : Set ℂ) :=
  MovingFlight.Sheet (tiltedMap F₀ A) (fun t => {z | t ∈ S ∧ z ∈ localDisk})

theorem tilted_sheet (h : FamilyReturn.Inputs F₀ Ω A S δ)
    (hi : ∀ t ∈ S, LiftIncrement.Input (F₀ t) (A t)) : LocalSheet F₀ A S := by
  refine HolomorphicCollar.slice_sheet h.domain isOpen_ball
    (fun t ht _ hz => local_analytic (hi _ ht) hz) ?_
    (fun t ht => CylinderLift.twisted_local_inj (hi _ ht))
  intro z hz t ht
  have ha := ((turn_jet.1 _ (mem_univ _)).comp (h.angle t ht)).fun_mul
    (analyticAt_const (v := z))
  have hh := h.analytic (t,turn (A t)*z) ⟨ht,LocalShift.maps (hi _ ht) hz⟩
  exact hh.comp (f := fun t => (t,turn (A t)*z)) (analyticAt_id.prod ha)

theorem local_step_iff (h : LocalSheet F₀ A S)
    (hp : ∀ᶠ p in 𝓝 ξ, p.1 ∈ S ∧ P₂ p ∈ localDisk)
    (he : ∀ᶠ p in 𝓝 ξ, tiltedMap F₀ A p.1 (P₂ p) = P₃ p) :
    AnalyticAt ℂ P₂ ξ ↔ AnalyticAt ℂ P₃ ξ := by
  let V (t : ℂ) := {z | t ∈ S ∧ z ∈ localDisk}
  have ht : P₂ ξ ∈ V ξ.1 := hp.self_of_nhds
  constructor
  · intro hx
    apply AnalyticAt.congr _ he
    exact (HolomorphicCollar.sheet_analytic h ht).comp (f := fun p => (p.1,P₂ p))
      (analyticAt_fst.prod hx)
  intro hy
  have hm : P₃ ξ ∈ tiltedMap F₀ A ξ.1 '' V ξ.1 := ⟨_,ht,he.self_of_nhds⟩
  have hh := (HolomorphicCollar.inverse_analytic h hm).comp (f := fun p => (p.1,P₃ p))
    (analyticAt_fst.prod hy)
  apply hh.congr
  filter_upwards [hp,he] with p hv hq
  change invFunOn (tiltedMap F₀ A p.1) (V p.1) (P₃ p) = P₂ p
  rw [← hq]
  exact (h.injective _).leftInvOn_invFunOn hv

end LeanLibrary.EscapePaths
