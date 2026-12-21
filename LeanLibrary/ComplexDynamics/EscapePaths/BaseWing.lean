module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseAlignment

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


/-- The perturbed lift on the first strip. The integer matching the
specified logarithmic sheet is retained at the incoming end. -/
theorem OriginLimit.base_wing (h : OriginLimit f₅ F S)
    (hu : MarkedStrip.Parametrization Qzero U) (ho : FirstOutlet f₅ Y)
    (hw : WingReading Q₀ D₀ Y (outValue U) (-e.loss) (f₅ 0).direction 0
      η₀ g A X Z r R v δ k m₁) (hs : η₀ = 1 ∨ η₀ = -1) :
    v = 4 ∧ ∃ ρ > 0, ρ ≤ δ ∧ ∃ Zₙ,
      MovingSection baseAction (fun n => (f₅ n).repelling) baseExterior
        (fun n => (f₅ n).angle) k Z (ball 4 ρ) Zₙ ∧
      let s := (f₅ 0).direction
      let P := projectedSection Zₙ s (fun n => (f₅ n).offset)
      let H := insertAt P (fun n => (f₅ n).second)
      let E := fun n => (f₅ n).escapingSet
      TraceBand H (fun n => (f₅ n).span) (tipProjection Z s 0 4) (returnTest s E) E ∧
      (∃ L > R, ∀ z ∈ wing η₀ L, ∀ a,
        InverseAt (originExtended f₅ baseAction) H s a z (tipProjection Z s 0 (X z))) ∧
      (∀ w ∈ outlet (-e.loss), 4-Y w ∈ ball 4 ρ → ∀ a,
        Flow (a,w) (atFlight H (fun n => (f₅ n).flight)) (tipProjection Z s 0 (4-Y w))) := by
  obtain ⟨rfl',L,hL,hh⟩ := hw.full.base_value hu hs
  subst v
  obtain ⟨ρ,hρ,hd,Zₙ,hm,hp⟩ := hw.section_at.motion ho base_planar.fixed
    (base_family.at_root turn_jet.2.1) base_reads (by norm_num)
  have hi := h.base_inlet hu
  have ht := (h.trace hi hu).project hp hρ
    ((hw.section_at.regular _ _) 4 (mem_ball_self hw.section_at.pos)).continuousAt
  refine ⟨rfl,ρ,hρ,hd,Zₙ,hm,ht,?_,?_⟩
  · have hl := (inlet_decay hu).zero.const_sub (4:ℂ)
    rw [sub_zero] at hl
    obtain ⟨M,hM,hx⟩ := wing_at hs (hl.eventually (ball_mem_nhds _ hρ)) L
    refine ⟨M,hL.trans hM,fun z hz a => ?_⟩
    have hz' := wing_inlet ((hw.branch.nonneg.trans hw.full.later.le).trans (hL.trans hM).le) hz
    rw [hh (wing_mono hM.le hz)]
    exact (h.fast_read (origin_fits f₅)).at_tip (f₅ 0).sign_direction hm hp hz'
      (hx z hz) (hw.section_at.inside (ball_subset_ball hd (hx z hz))) (hi.second h.large a hz')
  intro w hw hv a
  have he := (MovingOutlet.second_exit (f₄ := f₅) ho a hw).1
  have hm' := (phase_flow a w).apply he (hp.chart a _ hv)
  exact hm'

end LeanLibrary.EscapePaths
