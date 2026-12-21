module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeDynamics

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


theorem local_trip_iff (h : LocalSheet F₀ A S)
    (hp : ∀ᶠ p in 𝓝 ξ, p.1 ∈ S)
    (ht : ∀ᶠ p in 𝓝 ξ, Trip (F₀ p.1) (A p.1) n (P₂ p) (P₃ p)) :
    AnalyticAt ℂ P₂ ξ ↔ AnalyticAt ℂ P₃ ξ := by
  induction n generalizing P₃ with
  | zero =>
    have he : P₂ =ᶠ[𝓝 ξ] P₃ := ht.mono fun _ hr => hr.last
    exact ⟨fun ha => ha.congr he,fun ha => ha.congr he.symm⟩
  | succ n ih =>
    let Z (p : ℂ × ℂ) := (tiltedMap F₀ A p.1)^[n] (P₂ p)
    have hh : ∀ᶠ p in 𝓝 ξ, Trip (F₀ p.1) (A p.1) n (P₂ p) (Z p) :=
      ht.mono fun _ hq => (hq.cut (Nat.le_succ n)).1
    refine (ih hh).trans (local_step_iff h (hp.and (hh.mono fun _ hq => hq.terminal)) ?_)
    filter_upwards [ht] with p hq
    exact (iterate_succ_apply' (tiltedMap F₀ A p.1) n (P₂ p)).symm.trans hq.last

theorem local_shift_iff (h : LocalSheet F₀ A S)
    (hi : ∀ t ∈ S, LiftIncrement.Input (F₀ t) (A t))
    (hp : ∀ᶠ p in 𝓝 ξ, p.1 ∈ S)
    (ht : ∀ᶠ p in 𝓝 ξ, Shift (F₀ p.1) (A p.1) m₁ (P₂ p) (P₃ p)) :
    AnalyticAt ℂ P₂ ξ ↔ AnalyticAt ℂ P₃ ξ := by
  rcases le_total 0 m₁ with hk|hk
  · exact local_trip_iff h hp (n := m₁.toNat)
      ((hp.and ht).mono fun _ hv => hv.2.forward (hi _ hv.1) (Int.toNat_of_nonneg hk).symm)
  exact (local_trip_iff h hp (n := (-m₁).toNat)
    ((hp.and ht).mono fun _ hv =>
      hv.2.symm.forward (hi _ hv.1) (Int.toNat_of_nonneg (neg_nonneg.mpr hk)).symm)).symm

theorem cone_joint (h : FamilyReturn.Inputs F₀ Ω A S δ)
    (hc : ∀ t ∈ S, SignedCone (F₀ t) (A t) (U₁ t) (X₁ t) (R₁ t) H₀)
    (ha : ∀ t ∈ S, ∀ w ∈ LocalShift.entry H₀, AnalyticAt ℂ (uncurry U₁) (t,w))
    (ht : t ∈ S) (hz : z ∈ cone H₀) : AnalyticAt ℂ (uncurry X₁) (t,z) := by
  obtain ⟨k,hl,hr⟩ := cut z
  have he := in_entry hz hl hr
  have hi := fun t ht => (hc t ht).input
  have hp : ∀ᶠ p in 𝓝 (t,z), p.1 ∈ S := continuousAt_fst.eventually (h.domain.eventually_mem ht)
  let W (p : ℂ × ℂ) := (p.1,p.2+k)
  have hw : AnalyticAt ℂ W (t,z) := analyticAt_fst.prod (analyticAt_snd.fun_add analyticAt_const)
  apply (local_shift_iff (tilted_sheet h hi) hi hp (m₁ := k) (P₃ := uncurry U₁ ∘ W) ?_).mpr
  · exact (ha _ ht _ he).comp (f := W) hw
  filter_upwards [hp,continuousAt_snd.eventually ((cone_open _).eventually_mem hz),
    hw.continuousAt.eventually (continuousAt_snd.eventually ((entry_open _).eventually_mem he))]
    with p hu hq hv
  exact (hc _ hu).shift _ hq _ hv

end LeanLibrary.EscapePaths
