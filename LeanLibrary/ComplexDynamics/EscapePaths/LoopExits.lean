module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopRetreat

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


def EscapeLog (F Y : ℂ → ℂ) (L : ℝ) (s c : ℂ) (b : J → ℂ) :=
  ∀ t, ∃ w ∈ outlet L, runsAway F (Y w) ∧ target (b t) = target (s*w+c)

theorem from_ray (h : ∀ t, ∃ w ∈ outlet L, Y w ∈ baseRay ∧ b t = s*w) :
    EscapeLog Q₀ Y L s 0 b := by
  intro t
  obtain ⟨w,hw,hv,ht⟩ := h t
  exact ⟨w,hw,base_ray_large hv,by rw [ht,add_zero]⟩

theorem EscapeLog.runs {t₀ : J} (h : EscapeLog F Y L s c b)
    (hy : AbelPair F D Y U L) (hs : s = 1 ∨ s = -1)
    (hw : w ∈ outlet L) (ht : target (s*w+c) = target (b t₀)) :
    runsAway F (Y w) := by
  obtain ⟨u,hu,hr,hv⟩ := h t₀
  rcases signed_order hs (ht.trans hv) with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (hy.runs hu).mp hr
  exact (hy.runs hw).mpr hr

theorem loopClock_target (b : J → ℂ) (x : ℝ) (i : ℕ) :
    target (loopClock b x-i) = target (b (tick x)) := by
  rw [← target_nat (loopClock b x-i) i,sub_add_cancel,loopClock_floor,target_shift]

theorem base_swap_runs (hz : runsAway Q₀ z) : runsAway Q₀ (4-z) := by
  have he : Q₀ (4-z) = Q₀ z := by rw [base_formula,base_formula]; ring
  rw [← runs_iff _ _ 1,iterate_one,he]
  exact (runs_iff _ _ 1).2 hz

theorem TipSection.escape (hs : TipSection F D Y L Z v δ k)
    (hy : AbelPair F D Y (outValue U) L) (hu : MarkedStrip.Parametrization g U)
    (hs' : s = 1 ∨ s = -1) (hz : z ∈ ball v δ) (hr : runsAway F z) :
    tipProjection Z s c z ∉ component (filledDomain F D Y (outValue U) L s c) := by
  intro hh
  refine hy.reject_large (c := c) hu hs' (hs.inside hz) ?_ (connectedComponentIn_subset _ _ hh)
  rw [← runs_iff _ _ k,(hs.history _ hz).value]
  exact hr

end LeanLibrary.EscapePaths
