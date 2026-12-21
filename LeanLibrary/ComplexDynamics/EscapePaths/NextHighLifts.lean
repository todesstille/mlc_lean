module

public import LeanLibrary.ComplexDynamics.EscapePaths.SecondPassage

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


/-- The induction for high queries does not require the terminal paths.
The O(1) loss at the marked lift is absorbed by the height cutoff. -/
theorem Gate.next_lifts (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hb : PassageBand U Uₙ G B Rₙ) (he : target v = U 1)
    (hc : Port F D Y U K₀ s c A₀ X) (hU : InletDecay U)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hg : Family F D G)
    (hl : SmallEnds F D) (hi : InvariantArc F D q σ) (hE : Reads F D G E)
    (ho : MovingOutlet Y (outlet K₀) G E E₁ Tₙ B B₁ s c)
    (hf : FastRead G Vₙ Tₙ Uₙ B B₁ s K₀)
    (hg' : Family X (component (filledDomain F D Y U K₀ s c)) Vₙ)
    (hp : HighLifts F D G E η₀ r) (ht : η₀ = 1 ∨ η₀ = -1)
    (hr : 0 < r) (hr' : r ≤ 1) (hρ : ρ ≤ aperture r) (hpos : 0 < ρ) :
    HighLifts X (component (filledDomain F D Y U K₀ s c)) Vₙ E₁ s (nextAperture r) := by
  intro g η r₀ hx
  obtain ⟨A,C,Z,R,w,δ,k,m,hw⟩ := hc.wing_reading hs hd hl hi hU hx
  obtain ⟨Pₙ,g',j,J₀,hp'⟩ := h.second_passage hb he hc.charts hU hs hd hg hw.full
    hp ht hr hr' hρ hpos
  have hn : w ≠ 0 := by intro hw'; exact hw.full.outside (hw' ▸ hs.inside)
  obtain ⟨d,hD,hδ,Zₙ',hm,hz⟩ := hw.section_at.motion ho hs.fixed
    (hg.at_root turn_jet.2.1) hE hn
  have hv := hp'.cone.project hz hD ((hw.section_at.regular _ _) w
    (mem_ball_self hw.section_at.pos)).continuousAt
  have hu := hp'.touch.insert (projectedSection Zₙ' s B₁)
  have hh₀ : ∀ᶠ z in east, z ∈ inlet ∧ C z ∈ ball w d :=
    east_inlet (at_inlet.and (hw.full.limit.eventually (ball_mem_nhds _ hD)))
  obtain ⟨H,hh⟩ := east_bound (hh₀.and hp'.entry)
  have he' (z) (hZ : z ∈ far H) (a : ℂ) :
      InverseAt Vₙ (insertAt (projectedSection Zₙ' s B₁)
        (visitGate B Wₙ Pₙ η₀ (-j))) s a z (tipProjection Z s c (C z)) := by
    obtain ⟨⟨hz',hC⟩,ht'⟩ := hh _ hZ
    exact hf.at_tip hc.sign hm hz hz' hC
      (hw.section_at.inside (ball_subset_ball hδ hC)) (ht' a)
  obtain ⟨M,hM,hx'⟩ := hw.high_inverse hv (nextAperture_pos hr) hu hg' hx he'
  exact ⟨_,_,m,M,hM,hv,hx'⟩

end LeanLibrary.EscapePaths
