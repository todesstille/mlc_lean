module

public import LeanLibrary.ComplexDynamics.EscapePaths.TraceEndpoint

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


/-- The window, the moving preimage over it and the exact reading on
the incoming end. The same choice of the integer is used throughout. -/
structure SecondPassage (F : ℂ → ℂ) (D : Set ℂ)
    (G Uₙ Wₙ Zₙ Yₙ : ℕ → ℂ × ℂ → ℂ)
    (B : ℕ → ℂ → ℂ) (Rₙ : ℕ → ℂ → ℝ)
    (E E₁ : ℕ → ℂ → Set ℂ) (s η₀ : ℂ) (r : ℝ)
    (X g : ℂ → ℂ) (w : ℂ) (m₁ : ℤ) (R : ℝ) : Prop where
  branch : ∃ T, LogSheet F D g η₀ (-η₀) T
  read : ∀ z ∈ steepSide (-η₀) r R, ∀ a, InverseAt G Yₙ η₀ a z (g (z+m₁))
  source : TraceCone Yₙ r w (returnTest η₀ E) E
  band : TraceBand (visitGate B Wₙ Yₙ η₀ (-m₁)) Rₙ w
    (returnTest s E₁) (fun n t => E n (B n t))
  cone : TraceCone (visitGate B Zₙ Yₙ η₀ (-m₁)) (nextAperture r) w
    (returnTest s E₁) (fun n t => E n (B n t))
  touch : Touching (visitGate B Wₙ Yₙ η₀ (-m₁)) (visitGate B Zₙ Yₙ η₀ (-m₁)) (nextAperture r)
  entry : ∀ᶠ z in east, ∀ a, SecondAt G Uₙ (visitGate B Wₙ Yₙ η₀ (-m₁)) B a z (X z)

theorem Gate.second_passage (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hb : PassageBand U Uₙ G B Rₙ) (he : target v = U 1)
    (hc : PassageCharts F D Y U K₀ A₀) (hU : InletDecay U)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hg : Family F D G)
    (hX : FullBranch F D U A X p ε τ w)
    (hp : HighLifts F D G E η₀ r) (hi : η₀ = 1 ∨ η₀ = -1)
    (hr : 0 < r) (hr' : r ≤ 1) (hρ : ρ ≤ aperture r) (hpos : 0 < ρ) :
    ∃ Yₙ g m R, SecondPassage F D G Uₙ Wₙ Zₙ Yₙ B Rₙ E E₁ s η₀ r X g w m R := by
  obtain ⟨Λ,hΛ,hl⟩ := h.incoming hb hc.incoming hc.omits he
  obtain ⟨T,g,hg',heq⟩ := hX.factor hc hU hs hd hi hΛ
  obtain ⟨Yₙ,b,m,R,_,ht,hq⟩ := hp hg'
  have hu := hb.middle hU (hg.at_root turn_jet.2.1) hc.drift hs.op hs.inside hs.hol
  have hw := h.trace_band hu ht hi (-m) hr hρ hpos
  have hi' : ∀ᶠ z in east, ∀ a, SecondAt G Uₙ (visitGate B Wₙ Yₙ η₀ (-m)) B a z (X z) := by
    filter_upwards [h.east_query hb.large hU hΛ hl hρ hpos hr hi (-m) R,heq,
      east_inlet at_inlet,east_inlet (inlet_next.eventually at_inlet)] with z hz hx hz' hu' a
    have hh := hq _ hz 0
    rw [Int.cast_neg,neg_add_cancel_right] at hh
    rw [hx]
    exact h.visit_inverse hb.large hi (-m) hz' (hl _ hu' a)
      (by rw [Int.cast_neg];exact hh)
  have he' := hw.incoming hb.large (X := X) (hi'.mono fun _ hz => (hz 0).1)
  let _ : (east).NeBot := (east_add 0).neBot
  have he'' := tendsto_nhds_unique he' (hX.limit.mono_left east_inlet)
  subst b
  exact ⟨Yₙ,g,m,R,⟨T,hg'⟩,hq,ht,hw,h.trace_cone hu hb.large ht hi (-m) hr hr' hρ hpos,
    h.touch hb.large hr hr' _ _ _,hi'⟩

end LeanLibrary.EscapePaths
