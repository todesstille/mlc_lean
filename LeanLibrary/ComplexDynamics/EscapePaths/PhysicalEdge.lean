module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalLoop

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

variable {B₃ : ℕ → ℂ → ℂ}


/-- The exit edge in the parent's original orientation. The offset in
the projection may depend on phase and is retained at both endpoints. -/
structure PhysicalEdge (D : Set ℂ) (E : ℕ → ℂ → Set ℂ) (f : J → ℂ)
    (C : ℕ → J → ℂ → ℂ) (s c : ℂ) (B₁ : ℕ → ℂ → ℂ)
    (Yₙ : ℕ → ℂ × ℂ → ℂ) (Y : ℂ → ℂ) : Prop where
  edge : ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
    let w := loopClock f (-x) - i
    (∀ a, Flow (a,w) Yₙ (Y w)) ∧ Y w ∉ D
  join : ∀ᶠ i : ℕ in atTop, MovingLink D E (target (s*f 0+c))
    (alongClock Yₙ (leftBy (tipOf C 0) i)) (projectedClock s B₁ (tipOf C 0))

theorem PhysicalLoop.edge (h : PhysicalLoop F D G b W Y L Tₙ B f C)
    (hc : PassageCharts F D Y U L A₀) (hd : LinkData F D G E b W q σ)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D Y (outlet L) K s c)
    (hs : TipSection F D Y L Z w δ k)
    (hm : MovingSection G Tₙ E B k Z (ball w ε) Zₙ) (he : ε ≤ δ)
    (ht : TipMotion (tipProjection Z s c) (ball w ε) (projectedSection Zₙ s B₁) E E₁ B)
    (hx : ∃ η > 0, ∀ z : ℂ, z+1 ∈ outlet (L-1) → ‖Y (z+1)‖ < η →
      X z ∈ D ∧ F (X z) = Y (z+1) ∧ X z ∈ ball w ε ∧
        ∀ a, SecondAt G Tₙ Vₙ B a z (X z)) :
    PhysicalEdge K E₁ f C s c B₁ (insertAt (projectedSection Zₙ s B₁) Vₙ)
      (tipProjection Z s c ∘ X) := by
  obtain ⟨η,hη,hx⟩ := hx
  have hh := h.deep hc hη
  constructor
  · filter_upwards [hh] with i hi x ha
    obtain ⟨_,hz,hy,hu⟩ := hi x ha
    obtain ⟨hv,hF,hw,hp⟩ := hx _ hz hy
    refine ⟨fun a => (phase_flow a _).apply (Wₙ := Vₙ) (G := projectedSection Zₙ s B₁) (hp a).1 (ht.chart a _ hw),
      hs.outside hj hv (ball_subset_ball he hw) ?_⟩
    rwa [hF]
  obtain ⟨l,hl,hr⟩ := h.origin
  filter_upwards [hh] with i hi
  have hu := hi 0 le_rfl
  simp only [neg_zero,loopClock_zero] at hu
  obtain ⟨hz,hz',hy,_⟩ := hu
  obtain ⟨hv,hF,hw,hp⟩ := hx _ hz' hy
  have h₁ := hc.earlier (h.inside 0) hl i
  have h₂ := hr.retreat ho (h.inside 0) i
  rw [Nat.add_right_comm l 1 i] at h₁ h₂
  have h₃ := hs.join_second hc hd ho hj hm he hz (lt_trans hz' (sub_one_lt L))
    h₁ h₂ hv hF hw hp
  have heq : projectedClock s B₁ (leftBy (tipOf C 0) i) = projectedClock s B₁ (tipOf C 0) :=
    funext fun _ => funext fun _ => signed_minus ho.sign _ _ _
  rwa [signed_minus ho.sign,heq] at h₃

end LeanLibrary.EscapePaths
