module

public import LeanLibrary.ComplexDynamics.EscapePaths.AnchoredLogs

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


def logMove (U₁ Λ₁ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (t : ℂ) :=
  A (U₁ t 2/criticalValue) - Λ₁ t 2

def resetLog (U₁ Λ₁ Z₁ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (p : ℂ × ℂ) :=
  Z₁ p.1 p.2 + logMove U₁ Λ₁ A p.1

theorem PanelLogs.reset (h : PanelLogs U X Λ Z R H₀) (hR : 4 ≤ R)
    (hy : target (A (U 2/criticalValue)) = U 2/criticalValue) :
    ∃ j : ℤ, A (U 2/criticalValue) - Λ 2 = j := by
  obtain ⟨j,hj⟩ := target_diff (hy.trans
    (band_target h.marked (in_panel_two hR (by simp [spine]))).symm)
  exact ⟨j,by rw [hj]; ring⟩

theorem LogPanels.anchor (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ S H₀)
    (ht : t ∈ S) (ha : AnalyticAt ℂ A (U₁ t 2/criticalValue)) (z : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => A (U₁ p.1 2/criticalValue)) (t,z) := by
  have he : (2:ℂ) ∈ openPanel (R₁ t) := by
    norm_num [openPanel]
    linarith [h.wide _ ht]
  exact ha.comp (f := fun p : ℂ × ℂ => U₁ p.1 2/criticalValue)
    (((h.panel _ ht _ he).comp (f := fun p => (p.1,(2:ℂ)))
      (x := (t,z)) (analyticAt_fst.prod analyticAt_const)).div_const)

theorem LogPanels.reset_panel (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ S H₀)
    (ht : t ∈ S) (ha : AnalyticAt ℂ A (U₁ t 2/criticalValue)) (hz : z ∈ openPanel (R₁ t)) :
    AnalyticAt ℂ (resetLog U₁ Λ₁ Λ₁ A) (t,z) := by
  apply ((h.panel_diff ht hz).fun_add (h.anchor ht ha z)).congr
  exact Eventually.of_forall (fun p => by simp only [liftDiff,resetLog,logMove]; ring)

theorem LogPanels.reset_cone (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ S H₀)
    (ht : t ∈ S) (ha : AnalyticAt ℂ A (U₁ t 2/criticalValue)) (hz : z ∈ cone H₀) :
    AnalyticAt ℂ (resetLog U₁ Λ₁ Z₁ A) (t,z) := by
  apply ((h.cone_diff ht hz).fun_add (h.anchor ht ha z)).congr
  exact Eventually.of_forall (fun p => by simp only [anchoredCone,resetLog,logMove]; ring)

end LeanLibrary.EscapePaths
