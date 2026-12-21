module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopStart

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


/-- Terminal join after moving i periods to the left on the outgoing side. -/
structure TerminalJoin (D : Set ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ)
    (C : ℕ → J → ℂ → ℂ) (Yₙ : ℕ → ℂ × ℂ → ℂ) (B B₁ : ℕ → ℂ → ℂ) (i : ℕ)
    (q : J → ℂ) (W : ℕ → J → ℂ → ℂ) : Prop where
  start : ∀ a, ∀ᶠ p in nearby a, atFlight Yₙ B p.1 (p.2,C p.1 0 p.2 - B₁ p.1 p.2 - i) =
    W p.1 0 p.2
  motion : TargetMotion E q W
  meets : Meets W (projectMotion C) 1 0
  anchor : q 1 = target (b 0)
  outside : ∀ t, q t ∉ D

theorem TerminalJoin.finish (h : TerminalJoin D E b C Yₙ B B₁ i q W)
    (hf : FlightClock Dₙ B B₁) (a : ℂ) (j : ℤ) :
    ∀ᶠ p in nearby a, onStrip Yₙ C j p.1 (stripLength Dₙ j i p.1) p.2 = W p.1 0 p.2 := by
  filter_upwards [h.start a,hf a] with p hp ht
  have he := entryTime_last ht C j i 0
  rw [sub_zero,exitTime_zero] at he
  rw [onStrip,he]
  exact hp

theorem TerminalJoin.passage (h : TerminalJoin D E b C Yₙ B B₁ i q W)
    (hf : FlightClock Dₙ B B₁) (hc : LogMotion E b C)
    (ht : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (hi : EntryLift G Yₙ X m₁ R) (hm : Margins C B₁ i l₀ L δ (closedBall a (2*r)))
    (hr : R < L)
    (hu : TrackTube a r (stripLength Dₙ l₀ i) (onStrip Yₙ C l₀) E)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (stripLength Dₙ l₀ i n), ∀ z ∈ closedBall a (2*r),
        ‖onStrip Yₙ C l₀ n x z - v‖ ≤ ε) :
    EndPassage D G E (b 0) (projectMotion C) X v a r ε (l₀+m₁)
      (stripLength Dₙ l₀ i) (onStrip Yₙ C l₀) q W := by
  have hw (z : ℂ) (hz : z ∈ ball a r) := hi.start hc
    (hm.start hc ht (closedBall_subset_closedBall
      (show r ≤ 2*r by linarith [hu.pos]) (ball_subset_closedBall hz)) hr)
  exact ⟨hu,hs,fun z hz => (hw _ hz).1,fun z hz => (hw _ hz).2,
    fun z _ => h.finish hf z l₀,h.motion,h.meets,h.anchor,h.outside⟩

end LeanLibrary.EscapePaths
