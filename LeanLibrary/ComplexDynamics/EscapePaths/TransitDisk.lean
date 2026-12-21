module

public import LeanLibrary.ComplexDynamics.EscapePaths.TransitRead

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

/-- The exit time is k, hence the reading at k+1 on the unshifted
strip. This assertion includes all earlier times and k=0. -/
theorem stage_transit (h : u₀.Valid (tune a k z)) (ha : turn a = 1)
    (he : e.right (perturbAngle k z)) (hz : z ∈ outlet (-e.loss))
    (hi : i ≤ k) :
    let t := tune a k z
    let β := perturbAngle k z
    let P := e.chart (u₀.baseMap t) (u₀.patch t) β
    (twist (u₀.baseMap t) (turn t))^[i] criticalValue = P (i+1) ∧
      turn t * P (i+1) / criticalValue ≠ 0 ∧
      ‖turn t * P (i+1) / criticalValue‖ ≤ 27/20 := by
  intro t β P
  have hn := Calibration.normalized h.based he
  have hs : (i:ℝ)+1 ≤ β⁻¹.re-e.loss+1 := by
    unfold β perturbAngle
    rw [inv_inv,sub_re,natCast_re]
    change z.re < -e.loss at hz
    linarith [show (i:ℝ) ≤ k by exact_mod_cast hi]
  have hw : (i:ℂ)+1 ∈ OrbitComparison.band (β⁻¹.re-e.loss+1) :=
    ⟨by simp [AttractingSector.target],by simpa only [add_re,natCast_re,one_re] using hs⟩
  have ht : turn t = turn β := tune_turn ha k z
  rw [ht]
  refine ⟨normalized_iterate hn hs,div_ne_zero (mul_ne_zero
    (Complex.exp_ne_zero _) (hn.avoids hw).1) cv_nonzero,?_⟩
  rw [norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  have hb : ‖turn β * P (i+1)‖ ≤ 1/5 := hn.small _ hw
  linarith

theorem transit_disk (hf : Divergent (fun n => (f₀ n).toFrame)) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : Bornology.IsBounded K) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∀ z ∈ K, ∀ i ≤ p.2,
      let y := moved (fun n => (f₀ n).localAction) i p.1 (tune a p.2 z)
      y ∈ closedBall (0:ℂ) (27/20) ∧ y ≠ 0 := by
  obtain ⟨B,hB⟩ := hc.exists_norm_le
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_fst.eventually (Stage.parameters hf (‖a‖+1)),
    tendsto_snd.eventually (perturb_ready e hc),
    tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (B+1)))] with p hn he hp z hz i hi
  obtain ⟨hu,hy,hs⟩ := stage_transit (hn _ (tune_large (a := a) hp (hB _ hz)).2.2).1
    ha (he _ hz).1 (hk hz) hi
  dsimp only
  rw [Stage.iterate,hu,← mul_div_assoc,mem_closedBall_zero_iff]
  exact ⟨hs,hy⟩

theorem local_transit (e : Calibration) (hf : Divergent (fun n => (f₀ n).toFrame))
    (ha : turn a = 1) :
    InTransit a (outlet (-e.loss)) (ball 0 (27/8)) (fun n => (f₀ n).localAction) := by
  intro K hk hc
  refine ⟨_,closedBall_subset_ball (by norm_num : (27:ℝ)/20 < 27/8),isCompact_closedBall _ _,?_⟩
  filter_upwards [transit_disk hf ha hk hc.isBounded] with p hp z hz i hi using hp z hz i hi.le

end LeanLibrary.EscapePaths
