module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseJoin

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


theorem projected_reverse (C : ℕ → J → ℂ → ℂ) :
    projectMotion (reverseLog C) =
      fun n t => glass (projectMotion C n (unitInterval.symm t)) := by
  funext n t z
  exact (mirror_target _).symm

theorem reverse_tip (p : BoundaryLoop D b) :
    target (reverseClock b 0) = conj (target (b 0)) := by
  rw [reverseClock,unitInterval.symm_zero,← mirror_target,p.shift]
  simpa using congrArg (conj : ℂ → ℂ) (target_nat (b 0) 1)

/-- The attachment is always tested on the side where long inverse
branches develop to the right. The original loop is retained at the output. -/
def SignedApproach (s : ℂ) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ)
    (C : ℕ → J → ℂ → ℂ) : Prop :=
  (s = 1 → Approach F D (transient F D) G E (b 0) (projectMotion C) 0) ∧
  (s = -1 → Approach (mirror F) (flip D) (transient (mirror F) (flip D))
    (reverseFamily G) (reverseSet E) (reverseClock b 0) (projectMotion (reverseLog C)) 0)

theorem SignedApproach.attach (h : SignedApproach s F D G E b C)
    (hs : s = 1 ∨ s = -1) (hF : Sheet F D) (hc : IsPreconnected D) (h₁ : (1:ℂ) ∈ D)
    (hp : s = 1 → EndCharts F D) (hn : s = -1 → EndCharts (mirror F) (flip D))
    (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : LogMotion E b C) :
    FirstAttachments F D (transient F D) G E (target (b 0)) (projectMotion C) 0 := by
  rcases hs with he|he
  · exact p.attachments hF (transient_back F D) hc h₁ (hp he) hg hr hw.motion hw.meets
      turn_jet.2.1 (h.1 he)
  have hh := p.reflected.attachments hF.reflected (transient_back _ _) (connected_flip hc)
    (by simpa [flip] using h₁) (hn he) hg.reflected hr.reflected hw.reflected.motion
    hw.reflected.meets turn_jet.2.1 (h.2 he)
  rw [projected_reverse,reverse_tip p,← flip_transient] at hh
  exact hh.from_flip hw.meets

end LeanLibrary.EscapePaths
