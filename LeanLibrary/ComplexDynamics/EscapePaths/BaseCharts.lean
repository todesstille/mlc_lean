module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseEnds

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


theorem base_based : Based Qzero univ := Or.inl ⟨rfl,rfl⟩

theorem base_arc : ∃ q, InvariantArc Q₀ D₀ q slow ∧ Injective q := by
  obtain ⟨U,hU⟩ := RegularOrbit.reference_exists base_based.base
  exact ⟨_,arc_on_disk base_bound (fun _ _ => rfl) base_planar.fixed hU,input_injective hU⟩

theorem base_charts (hy : Repeller Qzero Y (1-e.loss))
    (ht : Tendsto (fun n : ℕ => Y (w-n)) atTop (𝓝 0))
    (hu : MarkedStrip.Parametrization Qzero U) :
    PassageCharts Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (normalizedCoeff Qzero) := by
  have hh := out_chart hy
  rw [show 1-e.loss-1 = -e.loss by ring] at hh
  have he : EqOn Q₀ (normalizeValue Qzero) (ball 0 (27/8)) := fun _ _ => rfl
  refine ⟨calibrated_pair hy hu base_bound he,base_cover,base_planar.fixed,
    inlet_mark hu,inlet_injective hu,fun _ hz => inlet_ne hu hz,inlet_analytic hu,
    hh.injective,hh.regular,covered_outlet (e := e) hy ht (normalized_drift base_based) he,
    normalized_drift base_based,?_⟩
  intro v
  simpa only [outValue,add_sub_right_comm v (1:ℂ),zero_div] using
    (left_collapse hy ht (v+1)).div_const criticalValue

theorem base_port (h : Port Q₀ D₀ Y (outValue U) L s c A₀ X)
    (hu : MarkedStrip.Parametrization Qzero U)
    (ho : IsOpen (filledDomain Q₀ D₀ Y (outValue U) L s c))
    (hn : deriv X 0 ≠ 0) :
    let V := component (filledDomain Q₀ D₀ Y (outValue U) L s c)
    DisksAt X V 1 ∧ (∀ a ∈ V, Two X a) ∧ SmallEnds X V ∧
      (s = 1 → EndCharts X V) ∧ (s = -1 → EndCharts (mirror X) (flip V)) := by
  obtain ⟨q,hq,_⟩ := base_arc
  have ht := h.two_planar base_planar (fun u _ => base_two u) hn
  exact ⟨h.sheet.critical_disks
    (h.critical_planar base_planar base_pullable hq.closed_post ho) ht,ht,
    h.small_planar base_planar (base_branches hu) hq,
    h.ends_planar base_planar (base_branches hu) hq⟩

end LeanLibrary.EscapePaths
