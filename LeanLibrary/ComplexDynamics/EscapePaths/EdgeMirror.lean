module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalEdge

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

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


def glassShift (B₁ : ℕ → ℂ → ℂ) := fun n z => angleMirror (B₁ n (angleMirror z))

def glassPath (C : ℕ → J → ℂ → ℂ) := fun n t => glass (C n t)

theorem MovingLink.reflected (h : MovingLink D E p B₂ B₃) :
    MovingLink (flip D) (reverseSet E) (conj p)
      (fun n => glass (B₂ n)) (fun n => glass (B₃ n)) := by
  obtain ⟨q,W,hm,hq,h₁,he⟩ := h
  refine ⟨_,_,hm.reflected,fun t => by simpa [flip] using hq t,by simp [h₁],?_⟩
  intro a
  filter_upwards [(phase_tend a).eventually (he _)] with p hp
  exact ⟨congrArg (starRingEnd ℂ) hp.1,congrArg (starRingEnd ℂ) hp.2⟩

theorem PhysicalEdge.reflected (h : PhysicalEdge D E b C (-1) c B₁ Yₙ Y) :
    PhysicalEdge (flip D) (reverseSet E) (conj ∘ b) (glassPath C) 1
      (angleMirror c) (glassShift B₁) (reverseFamily Yₙ) (mirror Y) := by
  constructor
  · filter_upwards [h.edge] with i hi x hx
    obtain ⟨hl,hh⟩ := hi x hx
    have hr : conj (loopClock (conj ∘ b) (-x) - i) = loopClock b (-x) - i := by
      simp only [← loopClock_conj,map_sub,map_natCast,starRingEnd_self_apply]
    constructor
    · intro a
      unfold mirror
      apply Flow.reflected
      rw [hr]
      exact hl _
    simp only [flip,mem_preimage,mirror,starRingEnd_self_apply,hr]
    exact hh
  filter_upwards [h.join] with i hi
  have he : (fun n => glass (alongClock Yₙ (leftBy (tipOf C 0) i) n)) =
      alongClock (reverseFamily Yₙ) (leftBy (tipOf (glassPath C) 0) i) := by
    funext n z
    simp [alongClock,leftBy,glass,reverseFamily,glassPath,tipOf]
  have he' : (fun n => glass (projectedClock (-1) B₁ (tipOf C 0) n)) =
      projectedClock 1 (glassShift B₁) (tipOf (glassPath C) 0) := by
    funext n z
    simp [projectedClock,glassShift,glass,glassPath,tipOf,mirror_target,angleMirror,add_comm]
  have hh := hi.reflected
  rw [he,he',mirror_target] at hh
  simpa only [angleMirror,neg_one_mul,map_add,map_neg,neg_add,neg_neg,comp_apply,one_mul] using hh

end LeanLibrary.EscapePaths
