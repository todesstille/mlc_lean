module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogDifference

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


def openPanel (r : ℝ) : Set ℂ := {z : ℂ | 1 < z.re ∧ z.re < r}

theorem openPanel_open (r : ℝ) : IsOpen (openPanel r) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem openPanel_convex (r : ℝ) : Convex ℝ (openPanel r) :=
  (convex_halfSpace_gt reLm.isLinear _).inter (convex_halfSpace_lt reLm.isLinear _)

theorem openPanel_in (hz : z ∈ openPanel r) (hr : r ≤ R) : z ∈ band R :=
  ⟨hz.1.le,hz.2.le.trans hr⟩

structure LogPanels (U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ) (R₁ : ℂ → ℝ) (S : Set ℂ)
    (H₀ : ℝ) : Prop where
  domain : IsOpen S
  wide : ∀ t ∈ S, 4 ≤ R₁ t
  width : ContinuousOn R₁ S
  logs : ∀ t ∈ S, PanelLogs (U₁ t) (X₁ t) (Λ₁ t) (Z₁ t) (R₁ t) H₀
  panel : ∀ t ∈ S, ∀ z ∈ openPanel (R₁ t), AnalyticAt ℂ (uncurry U₁) (t,z)
  extension : ∀ t ∈ S, ∀ z ∈ cone H₀, AnalyticAt ℂ (uncurry X₁) (t,z)

theorem calibrated_logs (h : FamilyReturn.Inputs F₀ Ω A S e.scale)
    (hi : SheetVertex.Sign s)
    (hc : ∀ t ∈ S, SignedCone (F₀ t) (A t) (surface e.strip (F₀ t) (Ω t) (A t) s)
      (X₁ t) (|(A t)⁻¹.re|-e.loss+1) e.rise)
    (hl : ∀ t ∈ S, PanelLogs (surface e.strip (F₀ t) (Ω t) (A t) s)
      (X₁ t) (Λ₁ t) (Z₁ t) (|(A t)⁻¹.re|-e.loss+1) e.rise) :
    LogPanels (SignedFatouSheet.inverse e.strip F₀ Ω A s) X₁ Λ₁ Z₁
      (fun t => |(A t)⁻¹.re|-e.loss+1) S e.rise := by
  have hm := signed_sheet e.selection.valid.pick h hi
  have ha (t) (ht : t ∈ S) (z) (hz : z ∈ openPanel (|(A t)⁻¹.re|-e.loss+1)) :=
    HolomorphicCollar.sheet_analytic hm (p := t) (x := z) ⟨ht,hz⟩
  refine ⟨h.domain,fun _ ht => (hc _ ht).width,?_,hl,ha,?_⟩
  · intro t ht
    have hh := (h.angle _ ht).continuousAt.inv₀ (h.sectorial _ ht).1
    exact (((continuous_re.continuousAt.comp hh).abs.sub continuousAt_const).add
      continuousAt_const).continuousWithinAt
  intro t ht z hz
  exact cone_joint (U₁ := SignedFatouSheet.inverse e.strip F₀ Ω A s) h hc
    (fun t hx w hw => ha t hx w ⟨hw.1,hw.2.1.trans_le (hc _ hx).width⟩) ht hz

end LeanLibrary.EscapePaths
