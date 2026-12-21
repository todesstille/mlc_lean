module

public import LeanLibrary.ComplexDynamics.EscapePaths.TransitDisk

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

theorem local_orbit_hol (hf : (f₀ n).Room) (ht : t ∈ ball (0:ℂ) (f₀ n).width)
    (hx : ∀ i < k, moved (fun j => (f₀ j).localAction) i n t ∈ closedBall (0:ℂ) (27/20)) :
    AnalyticAt ℂ (moved (fun j => (f₀ j).localAction) k n) t := by
  induction k with
  | zero => exact turn_jet.1 _ (mem_univ _)
  | succ k ih =>
    have hy := closedBall_subset_ball (by norm_num : (27:ℝ)/20 < 27/8) (hx k (by omega))
    have hz := hf.local_analytic (t,moved (fun j => (f₀ j).localAction) k n t) ⟨ht,hy⟩
    exact hz.comp (f := fun z => (z,moved (fun j => (f₀ j).localAction) k n z))
      (analyticAt_id.prod (ih fun i hi => hx i (by omega)))

theorem local_passage_hol (hf : Divergent (fun n => (f₀ n).toFrame)) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : Bornology.IsBounded K) :
    ∀ᶠ p : ℕ × ℕ in atTop, AnalyticOnNhd ℂ (passage (fun n => (f₀ n).localAction) a p.1 p.2) K := by
  obtain ⟨B,hB⟩ := hc.exists_norm_le
  have hd := transit_disk hf ha hk hc
  rw [← prod_atTop_atTop_eq] at hd ⊢
  filter_upwards [hd,tendsto_fst.eventually (Stage.room hf),
    tendsto_fst.eventually ((Stage.growing hf).eventually (eventually_gt_atTop (‖a‖+1))),
    tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (B+1)))] with p hp hn hw hq z hz
  have hu := mem_ball_zero_iff.mpr ((tune_large (a := a) hq (hB _ hz)).2.2.trans_lt hw)
  exact (local_orbit_hol hn hu (k := p.2) (fun i hi => (hp z hz i hi.le).1)).comp
    (f := tune a p.2) (tune_analytic hq (hB _ hz))

theorem transit_value (h : (f₀ n).Valid (tune a k z)) (ha : turn a = 1)
    (he : e.right (perturbAngle k z)) (hz : z ∈ outlet (-e.loss)) :
    let t := tune a k z
    let β := perturbAngle k z
    let P := e.chart ((f₀ n).baseMap t) ((f₀ n).patch t) β
    passage (fun j => (f₀ j).localAction) a n k z =
      turn t * (P (z+1+β⁻¹) / criticalValue) := by
  intro t β P
  have hh : z+1+β⁻¹ = (k:ℂ)+1 := by unfold β perturbAngle; rw [inv_inv];ring
  rw [hh,passage,Stage.iterate,(stage_transit h ha he hz le_rfl).1]

end LeanLibrary.EscapePaths
