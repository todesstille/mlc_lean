module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopInterior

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


theorem TraceBand.tubes (h : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hc : LogMotion E b C) (hf : FlightClock Dₙ B B₁) (hd : Tendsto Dₙ atTop atTop)
    (he : 0 < ε) :
    ∃ L > 1, ∀ i j a r, 0 < r → Margins C B₁ i j L δ (closedBall a (2*r)) →
      TrackTube a r (stripLength Dₙ j i) (onStrip Yₙ C j) E ∧
      ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (stripLength Dₙ j i n), ∀ z ∈ closedBall a (2*r),
        ‖onStrip Yₙ C j n x z - v‖ ≤ ε := by
  obtain ⟨L,hL,hb⟩ := h.interior hc hf he
  refine ⟨L,hL,fun i j a r hr hm => ?_⟩
  have hh := hb i j _ hm (isCompact_closedBall _ _)
  have ht := closedBall_subset_closedBall (show r ≤ 2*r by linarith) (x := a)
  refine ⟨⟨hr,stripLength_top hd _ _,?_,?_,?_⟩,?_⟩
  · filter_upwards [hh] with n hn x hx z hz
    obtain ⟨hy,ha,_⟩ := hn z hz x hx
    exact hy.comp (f := fun z => (z,entryTime C j n x z)) (analyticAt_id.prod ha)
  · filter_upwards [hh,hc.clock_joint (isCompact_closedBall a r)] with n hn hw
    let K := Icc 0 (stripLength Dₙ j i n) ×ˢ closedBall a r
    have hu : ContinuousOn (uncurry (entryTime C j n)) K :=
      ((hw.mono (prod_mono_left (subset_univ _))).add continuous_snd.continuousOn).add
        continuousOn_const
    intro p hp
    have he := (hn p.2 (ht hp.2) p.1 hp.1).1
    exact he.continuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℂ =>
      (p.2,entryTime C j n p.1 p.2)) (continuousWithinAt_snd.prodMk_nhds (hu p hp))
  · filter_upwards [hh] with n hn x hx z hz using (hn z (ht hz) x hx).2.2.2
  filter_upwards [hh] with n hn x hx z hz using (hn z hz x hx).2.2.1

theorem TraceBand.shrinks (h : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hf : FlightClock Dₙ B B₁) (hm : Margins C B₁ i l₀ L δ K) (ha : a ∈ K) (he : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ p in nearby a, ∀ x ∈ Icc M (stripLength Dₙ l₀ i p.1-M),
      ‖onStrip Yₙ C l₀ p.1 x p.2 - v‖ ≤ ε := by
  obtain ⟨L',_,hh⟩ := h ε he
  have ht := hm.interior hf ha (L'-L)
  rw [add_sub_cancel] at ht
  exact ⟨L'-L, ((hh a).and ht).mono fun _ hp _ hx => (hp.1 _ (hp.2 _ hx)).2.1.le⟩

end LeanLibrary.EscapePaths
