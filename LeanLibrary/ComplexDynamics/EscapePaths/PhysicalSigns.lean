module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalLifts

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


theorem PhysicalLifts.positive (h : PhysicalLifts F D G E f C 1 c B₁ B₂ δ) (hp : Sheet F D)
    (hd : Tendsto Dₙ atTop atTop) (hf : FlightClock Dₙ B₂ B₁)
    (hs : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c)) :
    PassageLifts F D G E (plusPath f c) (plusMotion C B₁) := by
  intro A X v τ hi hx _
  have hg := signed_large hp (s := 1) (Or.inl rfl) (g := A)
    (by simpa only [side,high,one_mul] using hi.hol)
    (by simpa only [side,high,one_mul] using hi.inside)
    (by simpa only [side,high,one_mul] using hi.right)
  obtain ⟨Zₙ,v',m,r,R,T,Z,ht,hh,hi',he⟩ := h hg
  obtain ⟨hv,M,hm⟩ := hx.align (signed_right_pos ht) hi'
  subst v'
  exact ⟨_,_,_,_,_,_,_,_,_,he.lift hd hf hs hh hm F⟩

theorem PhysicalLifts.negative (h : PhysicalLifts F D G E f C (-1) c B₁ B₂ δ) (hp : Sheet F D)
    (hd : Tendsto Dₙ atTop atTop) (hf : FlightClock Dₙ (fun n => glass (B₂ n)) (glassShift B₁))
    (hs : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c)) :
    PassageLifts (mirror F) (flip D) (reverseFamily G) (reverseSet E)
      (reverseClock (minusPath f c)) (reverseLog (minusMotion C B₁)) := by
  rw [reverse_minus,reverse_minus_motion]
  intro A X v τ hi hx _
  have hh (t) (ht : t ∈ side (-1) 0) : conj t ∈ high 0 := by
    simpa [side,high] using ht
  have hg := signed_large hp (s := -1) (Or.inr rfl) (g := mirror A)
    (by simpa [flip,high,side] using flip_hol hi.hol (high_open 0))
    (fun t ht => hi.inside (hh _ ht))
    (by
      intro t ht
      have hh' := congrArg (conj : ℂ → ℂ) (hi.right _ (hh t ht))
      simpa [mirror,target,mirror_rotation,angleMirror] using hh')
  obtain ⟨Zₙ,v',m,r,R,T,Z,ht,ht',hi',he⟩ := h hg
  have hr : RightInverse (mirror F) (flip D) A (fun z => mirror T (z-m)) (conj v') r := by
    have heq : mirror (fun z => T (z-m)) = fun z => mirror T (z-m) := by
      funext z; simp [mirror]
    rw [← heq]
    exact signed_right_neg ht
  have hv (z : ℂ) (hz : z ∈ far R) (a : ℂ) :=
    (hi' (conj z) (by simpa [far] using hz) (angleMirror a)).reflected (a := a) (z := z)
  obtain ⟨hv',M,hm⟩ := hx.align hr hv
  have he' := he.reflected
  rw [← atFlight_flip] at he'
  have hs' (a) : Tendsto (uncurry (glassShift B₁)) (nearby a) (𝓝 (angleMirror c)) :=
    angle_cont.continuousAt.tendsto.comp ((hs _).comp (phase_tend a))
  rw [hv']
  exact ⟨_,_,_,_,_,_,_,_,_,he'.lift hd hf hs' ht'.reflected hm (mirror F)⟩

end LeanLibrary.EscapePaths
