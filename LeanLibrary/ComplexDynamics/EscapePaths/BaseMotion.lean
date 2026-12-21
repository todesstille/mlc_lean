module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginSurface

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


def baseAction (_n : ℕ) (p : ℂ × ℂ) := turn p.1 * Q₀ p.2
def baseExterior (_n : ℕ) (t : ℂ) := scaled t ⁻¹' ExteriorCylinder.start t

theorem base_family : Family Q₀ D₀ baseAction := by
  have hh (p : ℂ × ℂ) : AnalyticAt ℂ (baseAction 0) p :=
    ((turn_jet.1 _ (mem_univ _)).comp (f := Prod.fst) analyticAt_fst).fun_mul
      ((base_entire _ (mem_univ _)).comp (f := Prod.snd) analyticAt_snd)
  exact ⟨fun _ _ _ => Eventually.of_forall fun _ => hh _,
    fun _ _ _ => (hh _).continuousAt.tendsto.comp tendsto_snd⟩

theorem base_move (t z : ℂ) :
    scaled t (turn t * Q₀ z) = twist Qzero (turn t) (scaled t z) := by
  rw [twist,scaled_input]
  unfold scaled normalizeValue
  have h : turn t ≠ 0 := Complex.exp_ne_zero _
  have := cv_nonzero
  field_simp

theorem base_test (n : ℕ) (t z : ℂ) :
    z ∈ baseExterior n t ↔ baseAction n (t,z) ∈ baseExterior n t := by
  change scaled t z ∈ ExteriorCylinder.start t ↔
    scaled t (turn t * Q₀ z) ∈ ExteriorCylinder.start t
  rw [base_move]
  exact ((ExteriorCylinder.initial t).inv _ (show scaled t z ∈ source univ t from
    mem_univ _)).symm

theorem base_reads : Reads Q₀ D₀ baseAction baseExterior :=
  fun _ _ _ _ _ => Eventually.of_forall fun p => base_test p.1 p.2.1 p.2.2

theorem origin_fits (f : ℕ → Origin o) : OriginFitting f baseAction :=
  fun _ => Eventually.of_forall fun _ _ _ => rfl

theorem origin_offset (f : ℕ → Origin o) : OriginOffset f 0 := fun _ => tendsto_const_nhds

theorem OriginLimit.surface (h : OriginLimit f₅ g S) :
    ∃ Y U, Repeller Qzero Y (1-e.loss) ∧ MarkedStrip.Parametrization Qzero U ∧
      PassageCharts Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (normalizedCoeff Qzero) ∧
      MovingOutlet (outValue Y) (outlet (-e.loss)) baseAction baseExterior
        (fun n => (f₅ n).escapingSet) (fun n => (f₅ n).repelling) (fun n => (f₅ n).angle)
        (fun n => (f₅ n).offset) (f₅ 0).direction 0 ∧
      OriginMotion f₅ baseAction Q₀ D₀ (outValue Y) (outValue U) 0 ∧
      PanelMap (readMap Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0)
        (filledDomain Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0) g := by
  obtain ⟨Y,hy,⟨w,hw⟩,ht⟩ := h.repeller (Origin.germ f₅) base_based
  obtain ⟨U,hu,hi⟩ := h.inlet (Origin.germ f₅) base_based
  have hx := base_charts (e := e) hy hw hu
  have hf := origin_fits f₅
  have ho := origin_offset f₅
  have hg := base_family.at_root turn_jet.2.1
  have hr : OriginMotion f₅ baseAction Q₀ D₀ (outValue Y) (outValue U) 0 :=
    ⟨fun a _ _ hv => h.read_point ho ht hi hu hx.fixed hg base_reads a (hf a) hv⟩
  refine ⟨Y,U,hy,hu,hx,h.outlet_motion ho ?_ hx.outgoing hx.univalent ht
    (fun _ _ => Eventually.of_forall fun _ => rfl),hr,?_⟩
  · exact isOpen_lt continuous_re continuous_const
  exact hr.surface h hf ho ht hi hg
    ((closedBall_subset_ball (by norm_num : (2:ℝ) < 27/8)).trans base_bound)
    base_planar.op base_planar.hol hx.outgoing hx.incoming hx.inj

end LeanLibrary.EscapePaths
