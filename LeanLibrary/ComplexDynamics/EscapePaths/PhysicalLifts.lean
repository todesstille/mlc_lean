module

public import LeanLibrary.ComplexDynamics.EscapePaths.OrientedLoop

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


def PhysicalLifts (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (f : J → ℂ) (C : ℕ → J → ℂ → ℂ)
    (s c : ℂ) (B₁ B₂ : ℕ → ℂ → ℂ) (δ : ℝ) :=
  ∀ {g}, LogSheet F D g s s 0 →
    ∃ Zₙ v, ∃ m₁ : ℤ, ∃ r R, ∃ X Z : ℂ → ℂ, SignedRight F D s g (fun z => X (z-m₁)) v r ∧
      TraceBand Zₙ (flightSpan B₂ δ) v (returnTest s E) E ∧
      (∀ z ∈ far R, ∀ a, InverseAt G Zₙ s a z (X z)) ∧
      PhysicalEdge D E f C s c B₁ (atFlight Zₙ B₂) Z

theorem Gate.lift_data (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hb : PassageBand U Uₙ G B Rₙ) (he : target v = U 1)
    (hc : Port F D Y U K₀ s c A₀ X) (hU : InletDecay U)
    (hd : LinkData F D G E b W q σ) (hn : deriv F 0 ≠ 0) (hg : Family F D G)
    (hl : SmallEnds F D)
    (ho : MovingOutlet Y (outlet K₀) G E E₁ Tₙ B B₁ s c)
    (hf : FastRead G Vₙ Tₙ Uₙ B B₁ s K₀)
    (hp : HighLifts F D G E η₀ r) (ht : η₀ = 1 ∨ η₀ = -1)
    (hr : 0 < r) (hρ : ρ ≤ aperture r) (hpos : 0 < ρ)
    (hm : PhysicalLoop F D G b W Y K₀ Tₙ B f C)
    (hj : Rejects F D Y (outlet K₀) (component (filledDomain F D Y U K₀ s c)) s c)
    (hx : ExitShift Uₙ Tₙ B₂ Rₙ K₀) (hy : OutLog Y Λ Wₙ B₂ K₀ ρ L) (hr' : r ≤ 1) :
    PhysicalLifts X (component (filledDomain F D Y U K₀ s c)) Vₙ E₁ f C s c B₁ B₂ (-K₀) := by
  intro g h'
  obtain ⟨A,C',Z,R,w,δ,k,m,hw⟩ := hc.wing_reading hd.sheet hn hl hd.arc hU h'
  obtain ⟨Pₙ,g',j,J₀,hp'⟩ := h.second_passage hb he hc.charts hU hd.sheet hn hg hw.full
    hp ht hr hr' hρ hpos
  have hw' : w ≠ 0 := by intro hh; exact hw.full.outside (hh ▸ hd.sheet.inside)
  obtain ⟨d,hD,hδ,Zₙ',hm',hz⟩ := hw.section_at.motion ho hd.sheet.fixed
    hd.family hd.reads hw'
  have hv := hp'.band.project hz hD ((hw.section_at.regular _ _) w
    (mem_ball_self hw.section_at.pos)).continuousAt
  have heq : Rₙ = flightSpan B₂ (-K₀) := by
    funext n t
    rw [hx.span,flightSpan,sub_neg_eq_add]
  rw [heq] at hv
  have hh₀ : ∀ᶠ z in east, z ∈ inlet ∧ C' z ∈ ball w d :=
    east_inlet (at_inlet.and (hw.full.limit.eventually (ball_mem_nhds _ hD)))
  obtain ⟨H,hh⟩ := east_bound (hh₀.and hp'.entry)
  have he' (z) (hZ : z ∈ far H) (a : ℂ) :
      InverseAt Vₙ (insertAt (projectedSection Zₙ' s B₁)
        (visitGate B Wₙ Pₙ η₀ (-j))) s a z (tipProjection Z s c (C' z)) := by
    obtain ⟨⟨hz',hC⟩,ht'⟩ := hh _ hZ
    exact hf.at_tip hc.sign hm' hz hz' hC
      (hw.section_at.inside (ball_subset_ball hδ hC)) (ht' a)
  have hh' := hm.edge hc.charts hd ho hj hw.section_at hm' hδ hz
    (X := fun z => g' (η₀*Λ (z+1))) (Vₙ := atFlight (visitGate B Wₙ Pₙ η₀ (-j)) B₂)
    (hp'.exit h hx hy ht hr hρ hpos hD)
  exact ⟨_,_,m,_,H,tipProjection Z s c ∘ C',_,hw.east hc h',hv,he',hh'⟩

end LeanLibrary.EscapePaths
