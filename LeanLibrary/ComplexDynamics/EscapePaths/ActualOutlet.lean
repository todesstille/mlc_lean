module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletMirror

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


theorem covered_outlet {A₀ : ℂ} (h : Repeller g U (1-e.loss))
    (ht : Tendsto (fun n : ℕ => U (w-n)) atTop (𝓝 0)) (hd : Drift F A₀)
    (he : EqOn F (normalizeValue g) (ball 0 (27/8))) :
    OutSector F (outValue U) (outlet (-e.loss)) A₀ := by
  rw [show -e.loss = 1-e.loss-1 by ring]
  refine outlet_sector hd (out_chart h) (fun _ hz => (out_small h hz).1) ?_ (w := w-1) ?_
  · intro z hz hv
    have hu := (out_small h hz).2
    exact (he (mem_ball_zero_iff.mpr (by linarith : ‖outValue U z‖ < 27/8))).trans
      (out_abel h hz hv)
  simpa only [outValue,sub_right_comm w 1,sub_add_cancel,zero_div] using ht.div_const criticalValue

variable {f₃ : ℕ → Stage e.selection (d+1)}

/-- Both the outgoing limit and its analytic perturbation now come
from the actual strip operators of two consecutive generated stages.
There is no uniform bound on the height of the chosen stage. -/
theorem Parent.actual_outlet (h : ∀ n, Parent (f₂ n) (f₃ n))
    (hp : StageLimit f₂ g S) (hc : StageLimit f₃ g₂ S₂)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hg : Family F D G) (he : Matches f₂ G)
    (hoff : OffsetLimit f₃ c) :
    ∃ U, Repeller g U (1-e.loss) ∧
      OutSector F (outValue U) (outlet (-e.loss)) (normalizedCoeff g) ∧
      MovingOutlet (outValue U) (outlet (-e.loss)) G (fun n => (f₂ n).escapingSet)
        (fun n => (f₃ n).escapingSet) (fun n => (f₃ n).repelling) (fun n => (f₃ n).angle)
        (fun n => (f₃ n).offset) (f₃ 0).direction c := by
  obtain ⟨U,hu,⟨w,hw⟩,ht⟩ := hc.repeller (Parent.germ h hp) hp.based
  have heq : 1-e.loss-1 = -e.loss := by ring
  have hb := out_chart hu
  rw [heq] at hb
  refine ⟨U,hu,covered_outlet (e := e) hu hw (hp.transfer hs hg he).2
    (hp.disk hs hd hg he).2,Parent.motion h hp hc hs hd hg he hoff hb.regular hb.injective ?_ ht⟩
  intro z hz
  exact (out_small hu (by rw [heq]; exact hz)).2

end LeanLibrary.EscapePaths
