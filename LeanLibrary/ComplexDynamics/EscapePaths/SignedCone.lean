module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeLog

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


/-- Only use the strip on an interior overlap. This version does not
specify which vertical end goes to the origin. -/
structure SignedCone (F : ℂ → ℂ) (a : ℂ) (U X : ℂ → ℂ) (R H₀ : ℝ) : Prop where
  input : LiftIncrement.Input F a
  width : 4 ≤ R
  regular : AnalyticOnNhd ℂ U (band R)
  lifts : ∀ s, SheetVertex.Sign s → ∃ Λ, Lift s (band R) U Λ
  hol : AnalyticOnNhd ℂ X (cone H₀)
  nz : ∀ z ∈ cone H₀, X z ≠ 0
  match_on : EqOn X U (LocalShift.entry H₀)
  shift : ∀ z ∈ cone H₀, ∀ k : ℤ, z+k ∈ LocalShift.entry H₀ →
    Shift F a k (X z) (U (z+k))

theorem signed_cone_of_room (hc : Room F a U R H₀) (hb : Based F S) :
    SignedCone F a U (ConicalChart.sheet F a U H₀) R H₀ :=
  ⟨hc.strip.input,hc.strip.width,hc.strip.normal.analytic,fun _ hs => normalized_lift hs hc.strip.normal,hc.regular,
    fun _ hz => hc.nonzero hb hz,fun _ hz => hc.agrees hz,
    fun _ hz _ hw => hc.overlap_shift hz hw rfl⟩

theorem conj_cone (hz : z ∈ cone H₀) : conj z ∈ cone H₀ := by
  simpa [ConicalChart.cone] using hz

theorem conj_entry (hz : z ∈ LocalShift.entry H₀) : conj z ∈ LocalShift.entry H₀ := by
  simpa [LocalShift.entry] using hz

theorem reflect_shift (h : Shift (mirror F) (angleMirror a) m₁ v w) :
    Shift F a m₁ (conj v) (conj w) := by
  obtain ⟨m,n,u,hx,hy,he⟩ := h
  exact ⟨m,n,conj u,by simpa only [mirror_twice,mirror_twice_angle] using reflect_trip hx,
    by simpa only [mirror_twice,mirror_twice_angle] using reflect_trip hy,he⟩

theorem SignedCone.reflect (h : SignedCone (mirror F) (angleMirror a) U X R H₀) :
    SignedCone F a (mirror U) (mirror X) R H₀ := by
  refine ⟨flip_input h.input,h.width,ReflectedChild.mirror_analytic h.regular,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨Λ,hΛ⟩ := h.lifts (-s) (flip_sign hs)
    exact ⟨_,reflected_lift hΛ hs⟩
  · intro z hz
    have hh := (h.hol _ (conj_cone hz)).star_star
    change AnalyticAt ℂ (mirror X) (conj (conj z)) at hh
    rwa [starRingEnd_self_apply] at hh
  · intro z hz
    simpa [mirror] using h.nz _ (conj_cone hz)
  · intro z hz
    exact congrArg (conj : ℂ → ℂ) (h.match_on (conj_entry hz))
  intro z hz k hw
  have he := reflect_shift (h.shift _ (conj_cone hz) k (by simpa using conj_entry hw))
  simpa [mirror] using he

end LeanLibrary.EscapePaths
