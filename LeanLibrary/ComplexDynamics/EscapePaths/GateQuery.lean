module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateDecay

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


/-- The extra iterate is essential. The desired preimage is over the
value at z+1, in the coordinates already based at time 1. -/
def gateQuery (B : ℕ → ℂ → ℂ) (Wₙ : ℕ → ℂ × ℂ → ℂ) (s : ℂ) (j : ℤ)
    (n : ℕ) (p : ℂ × ℂ) := (B n p.1,s * Wₙ n (tickNext p) + j)

def visitGate (B : ℕ → ℂ → ℂ) (Wₙ Yₙ : ℕ → ℂ × ℂ → ℂ) (s : ℂ) (j : ℤ)
    (n : ℕ) := Yₙ n ∘ gateQuery B Wₙ s j n

theorem gateQuery_hol (hb : AnalyticAt ℂ (B n) t)
    (hw : AnalyticAt ℂ (Wₙ n) (t,z+1)) (s : ℂ) (j : ℤ) :
    AnalyticAt ℂ (gateQuery B Wₙ s j n) (t,z) :=
  (hb.comp (f := Prod.fst) (x := (t,z)) analyticAt_fst).prod
    ((analyticAt_const.fun_mul (hw.comp (f := tickNext) (tickNext_analytic (t,z)))).fun_add
      analyticAt_const)

theorem WindowLogs.query_panel (h : WindowLogs U P₂ P₃ t a s D S R H₀ ρ L)
    (hz : z+1 ∈ insideBand R 0) (hs : η₀ = 1 ∨ η₀ = -1) (j : ℤ) :
    turn a * target (η₀*(η₀*P₂ (t,z+1)+j)) = U (z+1) ∧
    (turn t * target (s*z) ∈ S → turn a * target (η₀*(η₀*P₂ (t,z+1)+j)) ∈ D) := by
  rw [shifted_target hs]
  refine ⟨h.target_eq _ hz,fun hx => h.panel_read _ hz ?_⟩
  simpa using (show turn t * target (s*(z+↑(1:ℕ))) ∈ S by rw [signed_shift h.sign]; exact hx)

theorem WindowLogs.query_cone (h : WindowLogs U P₂ P₃ t a s D S R H₀ ρ L)
    (hz : z+1+1 ∈ cone H₀) (hs : η₀ = 1 ∨ η₀ = -1) (j : ℤ) :
    turn t * target (s*z) ∈ S → turn a * target (η₀*(η₀*P₃ (t,z+1)+j)) ∈ D := by
  rw [shifted_target hs]
  intro hx
  apply h.cone_read _ hz
  simpa using (show turn t * target (s*(z+↑(1:ℕ))) ∈ S by rw [signed_shift h.sign]; exact hx)

theorem visitGate_hol (hb : AnalyticAt ℂ (B n) t)
    (hw : AnalyticAt ℂ (Wₙ n) (t,z+1))
    (hy : AnalyticAt ℂ (Yₙ n) (B n t,s*Wₙ n (t,z+1)+m₁)) :
    AnalyticAt ℂ (visitGate B Wₙ Yₙ s m₁ n) (t,z) :=
  hy.comp (f := gateQuery B Wₙ s m₁ n) (gateQuery_hol hb hw s m₁)

end LeanLibrary.EscapePaths
