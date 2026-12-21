module

public import LeanLibrary.ComplexDynamics.EscapePaths.TraceCone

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


def Touching (Yₙ Wₙ : ℕ → ℂ × ℂ → ℂ) (ρ : ℝ) :=
  ∃ H, ∀ z ∈ inlet ∩ steep ρ H, ∀ a,
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), Yₙ p.1 p.2 = Wₙ p.1 p.2

theorem Touching.insert (ht : Touching Yₙ Wₙ ρ) (Zₙ : ℕ → ℂ × ℂ → ℂ) :
    Touching (insertAt Zₙ Yₙ) (insertAt Zₙ Wₙ) ρ := by
  obtain ⟨H,hh⟩ := ht
  refine ⟨H,fun z hz a => ?_⟩
  filter_upwards [hh _ hz a] with p hp
  rw [insertAt,insertAt,hp]

theorem InverseAt.congr (h : InverseAt G Yₙ s a z v)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), Yₙ p.1 p.2 = Wₙ p.1 p.2) :
    InverseAt G Wₙ s a z v := by
  refine ⟨h.1.congr he,?_⟩
  filter_upwards [he,h.2] with p hp hx
  rwa [← hp]

/-- At the next stage the logarithmic argument can have either sign
of real part. Continue from the right-hand overlap at the actual
integer offset of this sheet. -/
theorem TraceCone.lift_side (ht : TraceCone Yₙ ρ v P₁ E) (hρ : 0 < ρ)
    (hc : Touching Wₙ Yₙ ρ) (hg : Family F D G)
    (hs : LogSheet F D g s η₀ r) (hr : 0 ≤ R)
    (hl : ∀ z ∈ far R ∩ side η₀ r, ∀ a, InverseAt G Wₙ s a z (g (z+m₁))) :
    ∃ H > max r 0, ∀ z ∈ steepSide η₀ ρ H, ∀ a, InverseAt G Yₙ s a z (g (z+m₁)) := by
  obtain ⟨H,hH⟩ := hc
  refine ht.propagate (H₀ := H) (R := R) hρ hs.sign hg
    (X := fun z => g (z+m₁)) (r := r)
    (fun z hz => (hs.hol _ ((side_shift hs.sign _ _).mpr hz)).comp
      (f := fun z : ℂ => z+m₁) (analyticAt_id.fun_add analyticAt_const))
    (fun _ hz => hs.inside ((side_shift hs.sign _ _).mpr hz)) ?_
  rintro z ⟨hz,hu⟩ a
  exact (hl _ hz a).congr (hH _ ⟨hr.trans_lt hz.1,hu⟩ a)

theorem WingReading.high_inverse
    (h : WingReading F D Y U L s c η₀ g A X Z r R v δ k m₁)
    {F' : ℂ → ℂ} {D' : Set ℂ} {v' : ℂ}
    (ht : TraceCone Yₙ ρ v' P₁ E) (hρ : 0 < ρ)
    (hc : Touching Wₙ Yₙ ρ) (hg : Family F' D' G)
    (hs : LogSheet F' D' g s η₀ r)
    (hl : ∀ z ∈ far H₀, ∀ a, InverseAt G Wₙ s a z (tipProjection Z s c (X z))) :
    ∃ H > max r 0, ∀ z ∈ steepSide η₀ ρ H, ∀ a, InverseAt G Yₙ s a z (g (z+m₁)) := by
  have hr := h.branch.nonneg.trans h.full.later.le
  refine ht.lift_side hρ hc hg hs (hr.trans (le_max_left R H₀)) ?_
  intro z hz a
  have h₀ : max R H₀ < z.re := hz.1
  have hx : R < z.re := (le_max_left _ _).trans_lt h₀
  have hw : z ∈ quadrant η₀ r := ⟨hr.trans_lt hx,hz.2⟩
  rw [h.agrees _ ⟨hw,Or.inl hx⟩]
  exact hl z ((le_max_right _ _).trans_lt h₀) a

end LeanLibrary.EscapePaths
