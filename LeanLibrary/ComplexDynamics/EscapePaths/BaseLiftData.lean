module

public import LeanLibrary.ComplexDynamics.EscapePaths.ExitOrientation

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


theorem OriginLimit.base_data (h : OriginLimit f₅ F S)
    (hu : MarkedStrip.Parametrization Qzero U) (ho : FirstOutlet f₅ Y)
    (hp : Port Q₀ D₀ Y (outValue U) (-e.loss) (f₅ 0).direction 0 A₀ g)
    (hg : LogSheet g (FirstPortSet Y U (-e.loss) (f₅ 0).direction) A
      (f₅ 0).direction (f₅ 0).direction 0)
    (hb : Continuous b) (he : ∀ t, ∃ w ∈ outlet (-e.loss), runsAway Q₀ (Y w) ∧ b t = w) :
    let E := fun n => (f₅ n).escapingSet
    let V := FirstPortSet Y U (-e.loss) (f₅ 0).direction
    ∃ Zₙ v, ∃ m₁ : ℤ, ∃ r R, ∃ X Z : ℂ → ℂ, SignedRight g V (f₅ 0).direction A (fun z => X (z-m₁)) v r ∧
      TraceBand (firstTrace f₅ Zₙ) (flightSpan (fun n => (f₅ n).flight) e.loss) v
        (returnTest (f₅ 0).direction E) E ∧
      (∀ z ∈ far R, ∀ a, InverseAt (originExtended f₅ baseAction) (firstTrace f₅ Zₙ)
        (f₅ 0).direction a z (X z)) ∧
      ExitProfile V E b (f₅ 0).direction (firstExit f₅ Zₙ) Z := by
  obtain ⟨q,hq,_⟩ := base_arc
  obtain ⟨A',X,Z,R,v,δ,k,m,hw⟩ :=
    hp.wing_reading_planar base_planar (base_branches hu) hq hg
  obtain ⟨rfl',ρ,hρ,hd,Zₙ,hm,ht,⟨L,_,hh⟩,hx⟩ := h.base_wing hu ho hw hp.sign
  subst v
  have he' := ho.departures hp.charts hu hw.section_at hm hρ hd hb he hx
  exact ⟨Zₙ,_,m,_,L,tipProjection Z (f₅ 0).direction 0 ∘ X,_,hw.east hp hg,ht,
    fun z hz => hh _ (Or.inl hz),he'⟩

end LeanLibrary.EscapePaths
