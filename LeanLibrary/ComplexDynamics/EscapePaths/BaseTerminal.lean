module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseBend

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


def firstTrace (f : ℕ → Origin e.selection) (Zₙ : ℕ → ℂ × ℂ → ℂ) :=
  insertAt (projectedSection Zₙ (f 0).direction (fun n => (f n).offset)) (fun n => (f n).second)

def firstExit (f : ℕ → Origin e.selection) (Zₙ : ℕ → ℂ × ℂ → ℂ) :=
  atFlight (firstTrace f Zₙ) (fun n => (f n).flight)

def tipTime (f : ℕ → Origin e.selection) (Zₙ : ℕ → ℂ × ℂ → ℂ) (w : ℂ) (n : ℕ) (z : ℂ) :=
  Zₙ n (z,4-(f n).repelling (z,w))

theorem firstExit_time (f : ℕ → Origin e.selection) (Zₙ : ℕ → ℂ × ℂ → ℂ) (w : ℂ)
    (n : ℕ) (z : ℂ) :
    firstExit f Zₙ n (z,w) = target ((f 0).direction*tipTime f Zₙ w n z) := by
  simp only [firstExit,atFlight,firstTrace,insertAt,projectedSection,Origin.second_return (f n) (z,w),
    tipTime,Origin.offset,add_zero]

theorem FirstOutlet.terminal (h : FirstOutlet f₅ Y)
    (hc : PassageCharts Q₀ D₀ Y (outValue U) (-e.loss) A₀)
    (hu : MarkedStrip.Parametrization Qzero U)
    (hs : TipSection Q₀ D₀ Y (-e.loss) Z 4 δ k)
    (hm : MovingSection baseAction (fun n => (f₅ n).repelling) baseExterior
      (fun n => (f₅ n).angle) k Z (ball 4 r) Zₙ)
    (hd : r ≤ δ) (hw : w ∈ outlet (-e.loss)) (hz : runsAway Q₀ (Y w))
    (ht : 4-Y w ∈ ball 4 r) :
    ∃ q W, TargetMotion (fun n => (f₅ n).escapingSet) q W ∧
      (∀ t, q t ∉ FirstPortSet Y U (-e.loss) (f₅ 0).direction) ∧
      q 1 = target ((f₅ 0).direction*w) ∧
      (∀ n z, W n 0 z = firstExit f₅ Zₙ n (z,w)) ∧ ∀ n z, W n 1 z = target ((f₅ 0).direction*w) := by
  have hh (a : ℂ) : Flow (a,w) (fun n p => tipTime f₅ Zₙ p.2 n p.1) (Z (4-Y w)) := by
    have hy : Flow (a,w) (fun n => (f₅ n).repelling) (Y w) :=
      ⟨(h.chart a).analytic _ hw,(h.chart a).limit _ hw⟩
    have hx := (phase_flow a w).apply hy.swap_four (hm.chart a _ ht)
    exact hx
  have hv := ball_subset_ball hd ht
  have hr : runsAway Q₀ (Y (Z (4-Y w))) := by
    rw [← runs_iff _ _ k,(hs.history _ hv).value]
    exact base_swap_runs hz
  obtain ⟨q,W,hW,hq,h₁,h₀,he⟩ := h.join (B := tipTime f₅ Zₙ w)
    hc hu hw hz (hs.inside hv) hr (fun a => (hh a).fix_point.1) (fun a => (hh a).fix_point.2)
  exact ⟨q,W,hW,hq,h₁,fun n z => (h₀ n z).trans (firstExit_time _ _ _ _ _).symm,he⟩

end LeanLibrary.EscapePaths
