module

public import LeanLibrary.ComplexDynamics.EscapePaths.BandGlue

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


/-- The nonzero part of a horn given by finite parent histories.
All intermediate points must belong to the parent domain. -/
def recorded (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c v p : ℂ) :=
  ∃ w ∈ outlet L, ∃ z ∈ inlet, ∃ k, v = target (s*w+c) ∧
    History F D (Y w) (U z) k ∧ p = target (s*z)

def readDomain (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c : ℂ) := {v | ∃ p, recorded F D Y U L s c v p}

open scoped Classical

def readMap (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c v : ℂ) :=
  if h : ∃ p, recorded F D Y U L s c v p then h.choose else 0

theorem recorded.ne (h : recorded F D Y U L s c v p) : v ≠ 0 ∧ p ≠ 0 := by
  obtain ⟨_,_,_,_,_,rfl,_,rfl⟩ := h
  exact ⟨Complex.exp_ne_zero _,Complex.exp_ne_zero _⟩

theorem recorded.spec (h : v ∈ readDomain F D Y U L s c) :
    recorded F D Y U L s c v (readMap F D Y U L s c v) := by
  change ∃ p, _ at h
  rw [readMap,dite_eq_left h]
  exact h.choose_spec

theorem StageLimit.read_point (h : StageLimit f₀ g S) (ho : OffsetLimit f₀ c)
    (ht : OutletLimit f₀ Y) (hi : InletLimit f₀ (outValue U))
    (hu : MarkedStrip.Parametrization g₂ U)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G)
    (hr : Reads F D G (fun n => (f₀ n).parentExternal))
    (a : ℂ) (hf : ∀ᶠ p in nearby a, (f₀ p.1).Fits p.2 (frozen G p.1 ((f₀ p.1).angle p.2)))
    (hv : recorded F D Y (outValue U) (-o.loss) (f₀ 0).direction c v p) :
    Flow (a,v) (extended f₀ G) (turn a * p) ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), q.2.2 ∈ (f₀ q.1).escapingSet q.2.1 ↔
      extended f₀ G q.1 q.2 ∈ (f₀ q.1).escapingSet q.2.1 := by
  obtain ⟨w,hw,z,hz,k,hv,hk,rfl⟩ := hv
  obtain ⟨_,_,hc⟩ := h.finite ho ht hi hu hs hg hr a hw hz hv hk
  exact hc.glued h hf

end LeanLibrary.EscapePaths
