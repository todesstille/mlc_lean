module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseGerm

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

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}

variable {kSeq : ℕ → ℕ} {ζ : ℕ → ℂ}

theorem reverse_stage_transit (h : u₀.Valid (angleMirror (tune a k z))) (ha : turn a = 1)
    (he : e.right (perturbAngle k z)) (hz : z ∈ outlet (-e.loss))
    (hi : i ≤ k) :
    let t := tune a k z
    let β := perturbAngle k z
    let P := e.chart (u₀.reversedBase t) (u₀.reversedPatch t) β
    (twist (u₀.reversedBase t) (turn t))^[i] criticalValue = P (i+1) ∧
      turn t * P (i+1) / criticalValue ≠ 0 ∧
      ‖turn t * P (i+1) / criticalValue‖ ≤ 27/20 := by
  intro t β P
  have hn := Calibration.normalized h.reversed_based he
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

theorem reverse_transit_disk (hf : Divergent (fun n => (f₀ n).toFrame)) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : Bornology.IsBounded K) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∀ z ∈ K, ∀ i ≤ p.2,
      let y := moved (fun n => (f₀ n).reversedAction) i p.1 (tune a p.2 z)
      y ∈ closedBall (0:ℂ) (27/20) ∧ y ≠ 0 := by
  obtain ⟨B,hB⟩ := hc.exists_norm_le
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_fst.eventually (Stage.parameters hf (‖a‖+1)),
    tendsto_snd.eventually (perturb_ready e hc),
    tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (B+1)))] with p hn he hp z hz i hi
  obtain ⟨hu,hy,hs⟩ := reverse_stage_transit (hn (angleMirror (tune a p.2 z))
    (by simpa [angleMirror] using (tune_large (a := a) hp (hB _ hz)).2.2)).1
    ha (he _ hz).1 (hk hz) hi
  dsimp only
  rw [Stage.reversed_iterate,hu,← mul_div_assoc,mem_closedBall_zero_iff]
  exact ⟨hs,hy⟩

theorem reverse_transit_value (h : (f₀ n).Valid (angleMirror (tune a k z))) (ha : turn a = 1)
    (he : e.right (perturbAngle k z)) (hz : z ∈ outlet (-e.loss)) :
    let t := tune a k z
    let β := perturbAngle k z
    let P := e.chart ((f₀ n).reversedBase t) ((f₀ n).reversedPatch t) β
    passage (fun j => (f₀ j).reversedAction) a n k z =
      turn t * (P (z+1+β⁻¹) / criticalValue) := by
  intro t β P
  have hh : z+1+β⁻¹ = (k:ℂ)+1 := by unfold β perturbAngle; rw [inv_inv];ring
  rw [hh,passage,Stage.reversed_iterate,(reverse_stage_transit h ha he hz le_rfl).1]

end LeanLibrary.EscapePaths
