module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseLiftPos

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

theorem OriginLimit.first_negative (h : OriginLimit f₅ F S)
    (hu : MarkedStrip.Parametrization Qzero U) (ho : FirstOutlet f₅ Y)
    (hp : Port Q₀ D₀ Y (outValue U) (-e.loss) (f₅ 0).direction 0 A₀ g)
    (hb : Continuous b)
    (he : ∀ t, ∃ w ∈ outlet (-e.loss), Y w ∈ baseRay ∧ b t = (f₅ 0).direction*w)
    (hs : (f₅ 0).direction = -1) :
    PassageLifts (mirror g) (flip (FirstPortSet Y U (-e.loss) (f₅ 0).direction))
      (reverseFamily (originExtended f₅ baseAction))
      (reverseSet (fun n => (f₅ n).escapingSet)) (reverseClock b) (reverseLog (still b)) := by
  intro A X v τ hi hx _
  have hh (t) (ht : t ∈ side (f₅ 0).direction 0) : conj t ∈ high 0 := by
    simpa [side,high,hs] using ht
  have hg := signed_large hp.sheet hp.sign (g := mirror A)
    (by simpa [flip,high,side,hs] using flip_hol hi.hol (high_open 0))
    (fun t ht => hi.inside (hh _ ht))
    (by
      intro t ht
      have hh' := congrArg (conj : ℂ → ℂ) (hi.right _ (hh t ht))
      simpa [mirror,target,mirror_rotation,angleMirror,hs] using hh')
  have he' (t : J) : ∃ w ∈ outlet (-e.loss), runsAway Q₀ (Y w) ∧ reverseBase b t = w := by
    obtain ⟨w,hw,hy,ht⟩ := he (unitInterval.symm t)
    exact ⟨w,hw,base_ray_large hy,by simp [reverseBase,ht,hs]⟩
  obtain ⟨Zₙ,v',m,r,R,T,Z,ht,ht',hi',he''⟩ := h.base_data (b := reverseBase b) hu ho hp hg
    (hb.comp unitInterval.continuous_symm).neg he'
  rw [hs] at ht ht' hi' he'' hx ⊢
  have hr : RightInverse (mirror g) (flip (FirstPortSet Y U (-e.loss) (-1))) A
      (fun z => mirror T (z-m)) (conj v') r := by
    have heq : mirror (fun z => T (z-m)) = fun z => mirror T (z-m) := by
      funext z; simp [mirror]
    rw [← heq]
    exact signed_right_neg ht
  have hv (z : ℂ) (hz : z ∈ far R) (a : ℂ) :=
    (hi' (conj z) (by simpa [far] using hz) (angleMirror a)).reflected (a := a) (z := z)
  obtain ⟨hv',M,hm⟩ := hx.align hr hv
  have he₁ := he''.reflected
  rw [reverseBase_clock,firstExit,← atFlight_flip] at he₁
  rw [hv',reverse_still]
  have hl := he₁.lift (h.large 0 (by decide)) (h.clock_neg hs) ht'.reflected hm (mirror g)
  exact ⟨_,_,_,_,_,_,_,_,_,hl⟩

end LeanLibrary.EscapePaths
