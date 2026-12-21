module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualTransit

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

open TauCeti
variable {σ : J → J}

/-- If projection is nonzero off zero, the ordinary finite-step tests
already include the end tests. There is no extra estimate at unbounded
height in the logarithmic plane. -/
theorem StageLimit.full_read (h : StageLimit f₀ g S) (s : Sheet F D)
    (d : DisksAt F D 1) (b : Family F D G) (he : Matches f₀ G)
    (hn : ∀ z ∈ D, z ≠ 0 → F z ≠ 0)
    (hr : Reads F D G (fun n => (f₀ n).escapingSet)) :
    FullRead D G (fun n => (f₀ n).escapingSet) := by
  refine Stage.extend_reads h.large (fun t => h.agree_near s d b he t
    (mem_ball_self (by norm_num))) ?_
  intro t z hz hx
  filter_upwards [hr t z hz hx (hn _ hz hx)] with p hp _ _ using hp

theorem StageLimit.ordinary (h : StageLimit f₀ g S) (s : Sheet F D)
    (d : DisksAt F D 1) (b : Family F D G) (he : Matches f₀ G)
    (hn : ∀ z ∈ D, z ≠ 0 → F z ≠ 0)
    (hr : Reads F D G (fun n => (f₀ n).escapingSet)) (ha : turn a = 1) :
    Ordinary F D (normalizedCoeff g) G (fun n => (f₀ n).escapingSet) a := by
  obtain ⟨e⟩ := calibration_exists
  obtain ⟨U,hp,ho,ht⟩ := h.passages s d b he ha e
  exact ⟨U,_,hp,ho,ht,(h.full_read s d b he hn hr).deep a⟩

/-- Both root launches and all parameter matching follow from the
dynamical extension, the loop and the tracks at the previous level. -/
theorem StageLimit.from_tracks (h : StageLimit f₀ g S) (s : Sheet F D)
    (hd : DisksAt F D 1) (hj : IsJordanDomain D) (he : EndCharts F D)
    (hi : InvariantArc F D q σ) (hq : Injective q)
    (p : BoundaryLoop D b) (hg : Family F D G) (h₀ : Matches f₀ G)
    (hn : ∀ z ∈ D, z ≠ 0 → F z ≠ 0)
    (hr : Reads F D G (fun n => (f₀ n).escapingSet))
    (hw : TargetMotion (fun n => (f₀ n).escapingSet) (target ∘ b) W)
    (hm : Meets W W 0 1)
    (ht : Tracks F D G (fun n => (f₀ n).escapingSet) (b 0) W) :
    ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f₀ n).phase B := by
  refine h.crossing s hd hj he hi hq p hg h₀ (h.full_read s hd hg h₀ hn hr) hw hm ht ?_
  intro a ha
  have hp : turn a = 1 := by
    rcases ha with rfl|rfl
    · exact turn_one_iff.mpr ⟨-1,by norm_num⟩
    exact turn_one_iff.mpr ⟨1,by norm_num⟩
  obtain ⟨e⟩ := calibration_exists
  obtain ⟨u,hu⟩ := h.passages s hd hg h₀ hp e
  exact ⟨u,_,hu⟩

end LeanLibrary.EscapePaths
