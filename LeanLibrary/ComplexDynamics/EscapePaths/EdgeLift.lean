module

public import LeanLibrary.ComplexDynamics.EscapePaths.EdgeMirror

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


def plusPath (f : J → ℂ) (c : ℂ) := fun t => f t + c
def plusMotion (C : ℕ → J → ℂ → ℂ) (B : ℕ → ℂ → ℂ) :=
  fun n t z => C n t z + B n z
def minusPath (f : J → ℂ) (c : ℂ) := fun t => -f (unitInterval.symm t) + c
def minusMotion (C : ℕ → J → ℂ → ℂ) (B : ℕ → ℂ → ℂ) :=
  fun n t z => -C n (unitInterval.symm t) z + B n z

theorem reverse_minus (f : J → ℂ) (c : ℂ) :
    reverseClock (minusPath f c) = plusPath (conj ∘ f) (angleMirror c) := by
  funext t
  simp [reverseClock,minusPath,plusPath,angleMirror,add_comm]

theorem reverse_minus_motion (C : ℕ → J → ℂ → ℂ) (B : ℕ → ℂ → ℂ) :
    reverseLog (minusMotion C B) = plusMotion (glassPath C) (glassShift B) := by
  funext n t z
  simp [reverseLog,minusMotion,plusMotion,glassPath,glassShift,glass,angleMirror,add_comm]

theorem PhysicalEdge.lift (h : PhysicalEdge D E b C 1 c B₁ (atFlight Yₙ B) Y)
    (hd : Tendsto Dₙ atTop atTop) (hf : FlightClock Dₙ B B₁)
    (hs : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (ht : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hi : EntryLift G Yₙ X m₁ R) (F : ℂ → ℂ) :
    PassageLift F D G E (plusPath b c) (plusMotion C B₁) X v Yₙ B B₁ Dₙ δ c m₁ R Y := by
  refine ⟨hd,hf,hs,ht,hi,?_,?_⟩
  · filter_upwards [h.edge] with i hh x hx
    have he : loopClock (plusPath b c) (-x) - c = loopClock b (-x) := by
      rw [loopClock_floor,loopClock_floor,plusPath]
      ring
    simp only [he]
    exact ⟨(hh x hx).1,⟨0,(hh x hx).2⟩⟩
  apply Eventually.frequently
  filter_upwards [h.join] with i hh
  obtain ⟨q,W,hm,hq,h₁,he⟩ := hh
  refine ⟨q,W,?_,hm,?_,by simpa only [one_mul,plusPath] using h₁,hq⟩
  · intro a
    filter_upwards [he a] with p hp
    simpa only [plusMotion,add_sub_cancel_right,alongClock,leftBy,tipOf] using hp.1.symm
  intro K hK
  filter_upwards [on_compact hK (fun a _ => he a)] with n hn z hz
  simpa only [plusMotion,projectMotion,projectedClock,tipOf,comp_apply,one_mul] using (hn z hz).2

end LeanLibrary.EscapePaths
