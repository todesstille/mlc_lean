module

public import LeanLibrary.ComplexDynamics.EscapePaths.TraceBand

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


def returnTest (s : ℂ) (E : ℕ → ℂ → Set ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  turn p.1 * target (s*p.2) ∈ E n p.1

def Origin.second (f : Origin o) (p : ℂ × ℂ) := 4 - f.attracting p

theorem base_swap (n : ℕ) (t z : ℂ) :
    baseAction n (t,4-z) = baseAction n (t,z) := by
  rw [baseAction,baseAction,base_formula,base_formula]
  ring

theorem Origin.second_test (h : u₁.Early t z) (n : ℕ) :
    u₁.second (t,z) ∈ baseExterior n (u₁.angle t) ↔
      turn t * target (u₁.direction*z) ∈ u₁.escapingSet t := by
  rw [second,base_test,base_swap,← base_test]
  exact h.read

theorem OriginLimit.trace (h : OriginLimit f₄ g S)
    (hi : OriginInlet f₄ (outValue U)) (hu : MarkedStrip.Parametrization Qzero U) :
    TraceBand (fun n => (f₄ n).second) (fun n => (f₄ n).span) 4
      (returnTest (f₄ 0).direction (fun n => (f₄ n).escapingSet))
      (fun n t => baseExterior n ((f₄ n).angle t)) := by
  have hb := hi.band h.large (origin_fits f₄)
  have hm := hb.middle (inlet_decay hu) (base_family.at_root turn_jet.2.1)
    (normalized_drift base_based) base_planar.op (base_bound (mem_ball_self (by norm_num))) base_planar.hol
  intro ε he
  obtain ⟨L,hl,hh⟩ := hm ε he
  refine ⟨L,hl,fun a => ?_⟩
  filter_upwards [hh a,Origin.eventually_room h.large a] with p hp hr z hz
  obtain ⟨hx,hy⟩ := hz
  have hv := Origin.early_of_inside hr.1 hr.2 (w := z) ⟨by linarith,by linarith⟩
  refine ⟨analyticAt_const.fun_sub hv.analytic,?_,?_⟩
  · simpa only [Origin.second,sub_right_comm (4:ℂ) _ 4,sub_self,zero_sub,norm_neg]
      using hp z ⟨hx,hy⟩
  intro ht
  apply (Origin.second_test hv p.1).mpr
  rw [h.orientation p.1]
  exact ht

end LeanLibrary.EscapePaths
