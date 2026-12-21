module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseExitProfile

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


theorem ExitProfile.reflected (h : ExitProfile D E b (-1) Yₙ Y) :
    ExitProfile (flip D) (reverseSet E) (conj ∘ b) 1 (reverseFamily Yₙ) (mirror Y) := by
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
  simpa only [mirror_target,angleMirror,neg_one_mul,map_neg,neg_neg,map_sub,map_natCast,
    one_mul,comp_apply] using hi.reflected

theorem ExitProfile.lift (h : ExitProfile D E b 1 (atFlight Yₙ B) Y)
    (hd : Tendsto Dₙ atTop atTop) (hf : FlightClock Dₙ B (fun _ _ => 0))
    (ht : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hi : EntryLift G Yₙ X m₁ R) (F : ℂ → ℂ) :
    PassageLift F D G E b (still b) X v Yₙ B (fun _ _ => 0) Dₙ δ 0 m₁ R Y := by
  refine ⟨hd,hf,fun _ => tendsto_const_nhds,ht,hi,?_,?_⟩
  · filter_upwards [h.edge] with i hh x hx
    simp only [sub_zero]
    exact ⟨(hh x hx).1,⟨0,(hh x hx).2⟩⟩
  apply Eventually.frequently
  filter_upwards [h.join] with i hh
  rw [one_mul] at hh
  exact hh.terminal

def reverseBase (b : J → ℂ) := fun t => -b (unitInterval.symm t)

theorem reverseBase_clock (b : J → ℂ) : conj ∘ reverseBase b = reverseClock b := by
  funext t
  simp [reverseBase,reverseClock,angleMirror]

theorem reverse_still (b : J → ℂ) : reverseLog (still b) = still (reverseClock b) := rfl

end LeanLibrary.EscapePaths
