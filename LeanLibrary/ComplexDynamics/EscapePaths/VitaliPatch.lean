module

public import LeanLibrary.ComplexDynamics.EscapePaths.EventualSlope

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


/-- Local uniform convergence extends across the axis whenever
the limit is already known analytically beyond the overlap. -/
theorem patch_converges (ho : IsOpen V) (hc : IsPreconnected V)
    (hu : IsOpen D) (hm : D ⊆ V) (hw : w ∈ D)
    (ha : AnalyticOnNhd ℂ F V)
    (hh : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (P₀ n) V ∧ ∀ z ∈ V, ‖P₀ n z‖ ≤ R)
    (hl : ∀ z ∈ D, Tendsto (fun n => P₀ n z) atTop (𝓝 (F z))) :
    ∀ z ∈ V, Moves P₀ F z := by
  classical
  let ok (n) := AnalyticOnNhd ℂ (P₀ n) V ∧ ∀ z ∈ V, ‖P₀ n z‖ ≤ R
  let G (n) := if ok n then P₀ n else 0
  have he : ∀ᶠ n in atTop, G n = P₀ n := hh.mono fun _ h => ite_eq_left (show ok _ from h)
  have hg (n : ℕ) : AnalyticOnNhd ℂ (G n) V ∧ ∀ z ∈ V, ‖G n z‖ ≤ max R 0 := by
    unfold G
    split_ifs with h
    · exact ⟨h.1,fun z hz => (h.2 _ hz).trans (le_max_left ..)⟩
    exact ⟨fun _ _ => analyticAt_const,fun _ _ => by simp⟩
  have hb : TauCeti.IsLocallyBoundedOn G V := by
    apply TauCeti.isLocallyBoundedOn_def.mpr
    exact fun _ hk _ => ⟨_,fun n z hz => (hg n).2 z (hk hz)⟩
  have hp : AccPt w (𝓟 D) := frequently_mem_iff_neBot.mp
    (eventually_nhdsWithin_of_eventually_nhds (s := ({w}ᶜ)) (hu.eventually_mem hw)).frequently
  obtain ⟨f,hf,hq,hl'⟩ := TauCeti.vitali_of_tendsto (g := F) ho hc
    (fun n => (hg n).1.differentiableOn) hb hm (hm hw) hp
    (fun z hz => (hl z hz).congr' (he.mono fun n hn => congrFun hn.symm z))
  have heq := (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq ha hc (hm hw)
    (hq.eventuallyEq_of_mem (hu.mem_nhds hw))
  intro z hz
  have hi := of_domain ho hz (hf.analyticOnNhd ho) (Eventually.of_forall fun n => (hg n).1) hl'
  exact (hi.source (heq.eventuallyEq_of_mem (ho.mem_nhds hz)).symm).replace
    ((index_limit.eventually he).mono fun _ hh => congrFun hh.symm _)

end LeanLibrary.EscapePaths
