module

public import LeanLibrary.ComplexDynamics.EscapePaths.GermExit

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

variable {kSeq : ℕ → ℕ} {ζ : ℕ → ℂ}

theorem perturb_small (hk : Tendsto kSeq atTop atTop)
    (hx : Tendsto ζ atTop (𝓝 z)) :
    Tendsto (fun n => perturbAngle (kSeq n) (ζ n)) atTop (𝓝 0) := by
  have hc : Bornology.IsBounded (range ζ) := (hx.isCompact_insert_range.isBounded.subset (subset_insert _ _))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hk.eventually (Metric.tendstoUniformlyOn_iff.mp
    (tune_limit 0 hc) _ he)] with n hn
  simpa [tune,perturbAngle,dist_comm] using hn _ (mem_range_self n)

theorem perturb_grows (hk : Tendsto kSeq atTop atTop) (hx : Tendsto ζ atTop (𝓝 z)) :
    Tendsto (fun n => (perturbAngle (kSeq n) (ζ n))⁻¹.re) atTop atTop := by
  simp only [perturbAngle,inv_inv,sub_eq_add_neg]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk).atTop_add
    (continuous_re.continuousAt.tendsto.comp hx).neg

theorem transit_seq (h : StageLimit f₀ F S) (hu : RegularOrbit.Reference F U)
    (b : Canonical e F U g) (ha : turn a = 1) (hz : z ∈ outlet (-e.loss))
    (hk : Tendsto kSeq atTop atTop) (hx : Tendsto ζ atTop (𝓝 z)) :
    Tendsto (fun n => passage (fun j => (f₀ j).localAction) a n (kSeq n) (ζ n))
      atTop (𝓝 (outValue g z)) := by
  let β := fun n => perturbAngle (kSeq n) (ζ n)
  let t := fun n => a + β n
  have hβ : Tendsto β atTop (𝓝 0) := perturb_small hk hx
  have ht : Tendsto t atTop (𝓝 a) := by
    simpa only [add_zero,t] using (tendsto_const_nhds (x := a)).add hβ
  have hv : ∀ᶠ n in atTop, (f₀ n).Valid (t n) ∧ e.right (β n) := by
    filter_upwards [Stage.parameters h.large (‖a‖+1),ht.norm.eventually
      (gt_mem_nhds (lt_add_one _)),hk.eventually (perturb_ready e (hx.isCompact_insert_range.isBounded.subset (subset_insert _ _)))]
      with n hn hm hh
    exact ⟨(hn _ hm.le).1,(hh _ (mem_range_self n)).1⟩
  have hw : z+1 ∈ outlet (1-e.loss) := by
    change z.re < -e.loss at hz
    change (z+1).re < 1-e.loss
    rw [add_re,one_re]; linarith
  have hl := b.exit h.based hu (S₀ := fun n => (f₀ n).patch (t n))
    (perturb_grows hk hx) (hv.mono fun _ hn => ⟨hn.1.based,hn.2⟩) (fun _ hz => h.rotated hβ a hz) hw
  have he := ((turn_deriv a).continuousAt.tendsto.comp ht).mul
    ((hl.eval (u := id) tendsto_id (hx.add_const 1)).div_const criticalValue)
  rw [ha,one_mul] at he
  refine he.congr' ?_
  filter_upwards [hv,hx.eventually ((outlet_open _).eventually_mem hz)] with n hn hm
  exact (transit_value hn.1 ha hn.2 hm).symm

end LeanLibrary.EscapePaths
