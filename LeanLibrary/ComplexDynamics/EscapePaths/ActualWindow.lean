module

public import LeanLibrary.ComplexDynamics.EscapePaths.WindowLogs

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


theorem Stage.window_logs {f : Stage e.selection d} (hr : f.Room)
    (ht : t ∈ ball (0:ℂ) f.width)
    (hd : PanelData e (f.family ∘ f.angle) f.inverseFatou X₁ Λ₁ Z₁ f.angle
      (ball 0 f.width) ρ L) (hp : Slanted e ρ L)
    (hs : |(f.angle t)⁻¹.im| ≤ ρ*|(f.angle t)⁻¹.re|)
    (ha : AnalyticAt ℂ A (f.inverseFatou t 2/criticalValue))
    (he : target (A (f.inverseFatou t 2/criticalValue)) = f.inverseFatou t 2/criticalValue)
    (hm : ‖A (f.inverseFatou t 2/criticalValue)‖ ≤ r) :
    WindowLogs (fun z => f.attracting (t,z)) (logClock f.inverseFatou Λ₁ Λ₁ A)
      (logClock f.inverseFatou Λ₁ Z₁ A) t (f.angle t) f.direction
      (f.parentExternal (f.angle t)) (f.escapingSet t) (f.span t) e.rise ρ (tiltCost L r) := by
  have hh : f.span t = |(f.angle t)⁻¹.re|-e.loss+1-1 := by
    rw [span,(hr.forward ht).1,add_sub_cancel_right]
    rfl
  rw [hh]
  refine hd.joint.fit ht (hd.chart _ ht) (hd.tilt _ ht hs) hp.narrow f.sign_direction ha he hm
    (fun z hz => (Stage.early_of_inside hr ht (w := z) (by rwa [hh])).read.mpr)
    (fun _ hz => (Stage.cone_test hr ht (hd.chart _ ht) hz).mpr)

theorem Origin.window_logs {f : Origin e.selection} (hr : f.Room)
    (ht : t ∈ ball (0:ℂ) f.width)
    (hd : PanelData e (f.family ∘ f.angle) f.inverseFatou X₁ Λ₁ Z₁ f.angle
      (ball 0 f.width) ρ L) (hp : Slanted e ρ L)
    (hs : |(f.angle t)⁻¹.im| ≤ ρ*|(f.angle t)⁻¹.re|)
    (ha : AnalyticAt ℂ A (f.inverseFatou t 2/criticalValue))
    (he : target (A (f.inverseFatou t 2/criticalValue)) = f.inverseFatou t 2/criticalValue)
    (hm : ‖A (f.inverseFatou t 2/criticalValue)‖ ≤ r) :
    WindowLogs (fun z => f.attracting (t,z)) (logClock f.inverseFatou Λ₁ Λ₁ A)
      (logClock f.inverseFatou Λ₁ Z₁ A) t (f.angle t) f.direction
      (f.parentExternal (f.angle t)) (f.escapingSet t) (f.span t) e.rise ρ (tiltCost L r) := by
  have hh : f.span t = |(f.angle t)⁻¹.re|-e.loss+1-1 := by
    rw [span,(hr.forward ht).1,add_sub_cancel_right]
    rfl
  rw [hh]
  refine hd.joint.fit ht (hd.chart _ ht) (hd.tilt _ ht hs) hp.narrow f.sign_direction ha he hm
    (fun z hz => (Origin.early_of_inside hr ht (w := z) (by rwa [hh])).read.mpr)
    (fun _ hz => (Origin.cone_test hr ht (hd.chart _ ht) hz).mpr)

end LeanLibrary.EscapePaths
