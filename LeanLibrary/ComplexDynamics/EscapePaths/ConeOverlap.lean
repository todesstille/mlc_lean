module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedConeLog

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


theorem cheek_sub (hs : s = 1 ∨ s = -1) : cheek s H₀ ⊆ cone H₀ := by
  rw [cheek_cover]
  rcases hs with rfl|rfl
  · exact subset_union_left
  exact subset_union_right

theorem SignedCone.face_eq (h : SignedCone F a U X R H₀) (hs : s = 1 ∨ s = -1) :
    EqOn X U (cheek s H₀ ∩ band R) := by
  obtain ⟨u,hu,hu'⟩ := cheek_point H₀ hs
  have he := cone_entry (z := u) ⟨cheek_sub hs hu,hu'⟩
  exact (h.hol.mono (inter_subset_left.trans (cheek_sub hs))).eqOn_of_preconnected_of_eventuallyEq
    (h.regular.mono inter_subset_right)
    ((cheek_convex _ _).inter (convex_band _)).isPreconnected
    ⟨hu,in_panel_two h.width hu'⟩
    (h.match_on.eventuallyEq_of_mem ((entry_open H₀).mem_nhds he))

theorem SignedCone.band_eq (h : SignedCone F a U X R H₀) (hz : z ∈ cone H₀) (hb : z ∈ band R) :
    X z = U z := by
  rw [cheek_cover] at hz
  rcases hz with hh|hh
  · exact h.face_eq (.inl rfl) ⟨hh,hb⟩
  exact h.face_eq (.inr rfl) ⟨hh,hb⟩

theorem PanelLogs.face_eq (h : PanelLogs U X Λ Z R H₀)
    (hX : SignedCone F a U X R H₀) (hs : s = 1 ∨ s = -1) :
    EqOn Z Λ (cheek s H₀ ∩ band R) := by
  obtain ⟨u,hu,hu'⟩ := cheek_point H₀ hs
  refine equal_lifts ((cheek_convex _ _).inter (convex_band _)).isPreconnected
    ⟨hu,in_panel_two hX.width hu'⟩
    (h.lifted.regular.continuousOn.mono (inter_subset_left.trans (cheek_sub hs)))
    (h.marked.cont.mono inter_subset_right) ?_ (h.aligned ⟨cheek_sub hs hu,hu'⟩)
  intro z hz
  rw [h.lifted.projects z (cheek_sub hs hz.1),hX.face_eq hs hz,band_target h.marked hz.2]

theorem PanelLogs.band_eq (h : PanelLogs U X Λ Z R H₀)
    (hX : SignedCone F a U X R H₀) (hz : z ∈ cone H₀) (hb : z ∈ band R) :
    Z z = Λ z := by
  rw [cheek_cover] at hz
  rcases hz with hh|hh
  · exact h.face_eq hX (.inl rfl) ⟨hh,hb⟩
  exact h.face_eq hX (.inr rfl) ⟨hh,hb⟩

end LeanLibrary.EscapePaths
