module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReturnLog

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

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}


/-- The part of the parent's path construction needed to connect two
possibly different preimages of its marked endpoint. -/
structure LinkData (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (W : ℕ → J → ℂ → ℂ)
    (q : J → ℂ) (σ : J → J) : Prop where
  sheet : Sheet F D
  arc : InvariantArc F D q σ
  family : RootFamily 0 F D G
  reads : Reads F D G E
  boundary : BoundaryLoop D b
  motion : TargetMotion E (target ∘ b) W
  meets : Meets W W 0 1
  attached : FirstAttachments F D (transient F D) G E (target (b 0)) W 0

theorem LinkData.regular (h : LinkData F D G E b W q σ) : transient F D ⊆ regular_values :=
  h.arc.exterior.contains_transient.trans h.arc.cut.complement

theorem LinkData.connect (h : LinkData F D G E b W q σ)
    (hv : History F D (target v) (target (b 0)) k)
    (hu : History F D (target u) (target (b 0)) l) :
    ∃ x y, RealHistory 0 G (target v) k x (tipOf W 0) ∧
      RealHistory 0 G (target u) l y (tipOf W 0) ∧
      JoinedLog 0 E (transient F D) v u x y := by
  have hs := transient_back F D
  have hp := hs.beyond (h.boundary.outside 0)
  obtain ⟨C,_,hx,_⟩ := hv.realize h.sheet hs h.regular h.family hp (h.motion.near 0)
  obtain ⟨H,_,hy,_⟩ := hu.realize h.sheet hs h.regular h.family hp (h.motion.near 0)
  exact ⟨_,_,hx,hy,any_class h.regular (h.boundary.winds hs h.motion h.meets 0)
    (h.attached.history h.sheet hs h.regular h.family h.reads hp h.motion rfl hv hx)
    (h.attached.history h.sheet hs h.regular h.family h.reads hp h.motion rfl hu hy)⟩

theorem PassageCharts.earlier (h : PassageCharts F D Y U L A₀) (hw : w ∈ outlet L)
    (hv : History F D (Y w) p k) (n : ℕ) : History F D (Y (w-n)) p (k+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hh := h.backward hw
    have he : F (Y (w-↑(n+1:ℕ))) = Y (w-n) := hh.step n
    rw [Nat.add_succ k n]
    refine ⟨?_,by rw [iterate_succ_apply,he];exact ih.value⟩
    rintro (_|i) hi
    · exact hh.inside n
    rw [iterate_succ_apply,he]
    exact ih.inside _ (by omega)

end LeanLibrary.EscapePaths
