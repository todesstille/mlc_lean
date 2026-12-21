module

public import LeanLibrary.ComplexDynamics.EscapePaths.LimitSlope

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


theorem signed_side_mul (_hs : s = 1 ∨ s = -1) (hz : z ∈ side (-s) r) :
    s*z ∈ side (-1) r := by
  change r < (-s*z).im at hz
  change r < (-1*(s*z)).im
  simpa only [neg_mul,one_mul] using hz

theorem LogSheet.signed (h : LogSheet F D g 1 (-1) r) (hs : s = 1 ∨ s = -1) :
    LogSheet F D (fun z => g (s*z)) s (-s) r := by
  refine ⟨by rcases hs with rfl|rfl <;> simp,h.nonneg,fun _ hz =>
    (h.hol _ (signed_side_mul hs hz)).comp (f := fun z => s*z)
      (analyticAt_const.fun_mul analyticAt_id),fun _ hz => h.inside (signed_side_mul hs hz),
    fun _ hz => by simpa only [one_mul] using h.right _ (signed_side_mul hs hz),?_⟩
  obtain ⟨δ,hd,hh⟩ := h.away
  exact ⟨δ,hd,fun _ hz => hh _ (signed_side_mul hs hz)⟩

theorem signed_square (hs : s = 1 ∨ s = -1) (z : ℂ) : s*(s*z) = z := by
  rcases hs with rfl|rfl <;> simp

theorem Sheet.other_lift (h : Sheet F D) (hd : deriv F 0 ≠ 0)
    (hs : s = 1 ∨ s = -1) :
    ∃ δ > 0, InjOn F (closedBall 0 δ) ∧ ∃ R ≥ 0, ∀ u : ℂ, u.im < -R → ∀ v ∈ D,
      F v = target u → δ ≤ ‖v‖ → ∃ g, LogSheet F D g s (-s) R ∧ g (s*u) = v := by
  obtain ⟨δ,he,hi,R,hR,hh⟩ := h.punctured hd
  refine ⟨δ,he,hi,R,hR,fun u hu v hv hf hn => ?_⟩
  have hx : u ∈ side (-1) R := by
    change R < (-1*u).im
    rw [neg_one_mul,neg_im]; linarith
  obtain ⟨g,hg,hgu⟩ := hh _ hx _ hv hf hn
  exact ⟨_,hg.signed hs,by rw [signed_square hs,hgu]⟩

local notation "east" => Filter.comap Complex.re atTop

theorem east_log (h : FixedLog U X inlet) (hu : InletDecay U) (r : ℝ) :
    ∀ᶠ z in east, (X (z+1)).im < -r := by
  have he := hu.zero.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < Real.exp (2*Real.pi*(-r))
    by rw [norm_zero]; positivity))
  filter_upwards [east_inlet (inlet_next.eventually (at_inlet.and he))] with z hz
  exact target_below (by rw [h.projects _ hz.1]; exact hz.2)

end LeanLibrary.EscapePaths
