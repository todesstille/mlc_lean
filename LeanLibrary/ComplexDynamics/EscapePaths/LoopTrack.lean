module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopEdge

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


theorem Margins.limit (h : Margins C B₁ i l₀ L δ K)
    (hc : LogMotion E b C) (ht : Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (ha : a ∈ K) (x : ℝ) :
    L+x ≤ (loopClock b x + a + l₀).re ∧
    (loopClock b (-x) - c - i).re ≤ -δ-L-x := by
  have he := hc.entry_limit a l₀ x
  have hf := hc.exit_limit ht i x
  have hh : Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,x)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hg : Tendsto (fun p : ℕ × ℂ × ℝ => p.2.2)
      (atTop ×ˢ 𝓝 (a,x)) (𝓝 x) := continuousAt_snd.tendsto.comp tendsto_snd
  have hx := hh.eventually (h _ ha)
  exact ⟨le_of_tendsto_of_tendsto (hg.const_add L)
    (continuous_re.continuousAt.tendsto.comp
      (continuousAt_snd.tendsto.comp (tendsto_snd.comp he)))
    (hx.mono fun p hp => (hp p.2.2).1.le),
    le_of_tendsto_of_tendsto (continuous_re.continuousAt.tendsto.comp
      (continuousAt_snd.tendsto.comp (tendsto_snd.comp hf)))
    (hg.const_sub (-δ-L)) (hx.mono fun p hp => (hp p.2.2).2.le)⟩

theorem TraceBand.track (h : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hc : LogMotion E b C) (hf : FlightClock Dₙ B B₁) (hd : Tendsto Dₙ atTop atTop)
    (hm : Margins C B₁ i l₀ L δ K) (ha : a ∈ K)
    (ht : Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (hi : ∀ x : ℝ, 0 ≤ x → Flow (a,loopClock b x + a + l₀) Yₙ (X (loopClock b x + a + l₀)))
    (ho : ∀ x : ℝ, 0 ≤ x → Flow (a,loopClock b (-x)-c-i) (atFlight Yₙ B)
      (Y (loopClock b (-x)-c-i))) :
    LongTrack a v (stripLength Dₙ l₀ i) (onStrip Yₙ C l₀)
      (fun x => X (loopClock b x + a + l₀)) (fun x => Y (loopClock b (-x)-c-i)) := by
  refine LongTrack.of_edges (stripLength_top hd _ _) (fun x hx =>
    (hi x hx).lim.comp (hc.entry_limit a l₀ x)) ?_ (fun _ he => h.shrinks hf hm ha he)
  intro x hx
  have hu := (ho x hx).lim.comp (hc.exit_limit ht i x)
  have hp : Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,x)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  refine hu.congr' ?_
  filter_upwards [hp.eventually (hf a)] with p ht'
  change B p.1 p.2.1 = Dₙ p.1 + (B₁ p.1 p.2.1+p.2.1) at ht'
  simp only [comp_apply,uncurry,onStrip,entryTime_last ht',atFlight]

end LeanLibrary.EscapePaths
