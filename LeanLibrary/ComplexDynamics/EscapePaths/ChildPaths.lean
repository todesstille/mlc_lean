module

public import LeanLibrary.ComplexDynamics.EscapePaths.StagePaths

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


/-- The same argument applies from the top (quadratic) chart to the first
lower return, and from each lower return to the next one. -/
theorem LinkData.child (hd : LinkData F D G E b W q σ)
    (hi : Injective q) (hg : Family F D G) (hn : deriv F 0 ≠ 0)
    (hl : SmallEnds F D) (ht : η₀ = 1 ∨ η₀ = -1)
    (hp : HighLifts F D G E η₀ (coneWidth d))
    (h : StageLimit f₃ g₂ S₂) (hr : CalibratedHeight e (d+1) ρ L)
    (ha : PinnedGate f₃ ρ) (hs : OffsetLimit f₃ c)
    (he : (fun n => (f₃ n).parentExternal) = E)
    (hf : Fitting f₃ G) (hu : InletLimit f₃ U) (hU : InletDecay U)
    (ho : MovingOutlet Y (outlet (-e.loss)) G E (fun n => (f₃ n).escapingSet)
      (fun n => (f₃ n).repelling) (fun n => (f₃ n).angle)
      (fun n => (f₃ n).offset) (f₃ 0).direction c)
    (hc : PassageCharts F D Y U (-e.loss) A₀)
    (hj : Rejects F D Y (outlet (-e.loss))
      (filledDomain F D Y U (-e.loss) (f₃ 0).direction c) (f₃ 0).direction c)
    (hx : let V := filledDomain F D Y U (-e.loss) (f₃ 0).direction c
          ∀ {b}, BoundaryLoop V b →
            Port F D Y U (-e.loss) (f₃ 0).direction c A₀ X ∧
            StageMap f₃ X (component V) (extended f₃ G) ∧
            ((f₃ 0).direction = 1 → EndCharts X (component V)) ∧
            ((f₃ 0).direction = -1 → EndCharts (mirror X) (flip (component V)))) :
    HasPaths f₃ := by
  obtain ⟨b₁,C₁,hb,hC,f,C,hL⟩ := hd.orient hc hg ho hj hi hn
  obtain ⟨hP,hM,h₁,h₂⟩ := hx hb
  obtain ⟨Wₙ,Zₙ,v,M,hg',hv,Λ,hΛ⟩ := ha.both h hc hu hf he ho
  have hh := hu.band h.large hf
  have hR := h.fast_read hf
  have hH : HighLifts X (component (filledDomain F D Y U (-e.loss) (f₃ 0).direction c))
      (extended f₃ G) (fun n => (f₃ n).escapingSet) (f₃ 0).direction (coneWidth (d+1)) :=
    hg'.next_lifts hh hv hP hU hd.sheet hn hg hl hd.arc hd.reads ho
    hR hM.family hp ht (coneWidth_pos d) (coneWidth_one d) hr.allows hr.1.pos
  have hT : PhysicalLifts X (component (filledDomain F D Y U (-e.loss) (f₃ 0).direction c))
      (extended f₃ G) (fun n => (f₃ n).escapingSet) f C (f₃ 0).direction c
      (fun n => (f₃ n).offset) (fun n => (f₃ n).flight) (-(-e.loss)) :=
    hg'.lift_data hh hv hP hU hd hn hg hl ho hR hp ht (coneWidth_pos d)
    hr.allows hr.1.pos hL.toPhysicalLoop
    (fun z hz h' h'' => hj z hz h' (connectedComponentIn_subset _ _ h''))
    (Stage.exit_shift h.large) hΛ (coneWidth_one d)
  exact ⟨_,_,_,_,_,hM,h₁,h₂,⟨hb.cont,hb.shift,
    fun t hz => hb.outside t (connectedComponentIn_subset _ _ hz)⟩,hC,hH,
    hL.lifts h hs hM.sheet hT⟩

end LeanLibrary.EscapePaths
