module

public import LeanLibrary.ComplexDynamics.EscapePaths.GermPassage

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

theorem Canonical.exit (b : Canonical e F U g) (h : Based F S)
    (hu : RegularOrbit.Reference F U)
    (ht : Tendsto (fun n => (a₀ n)⁻¹.re) atTop atTop)
    (hs : ∀ᶠ n in atTop, Based (P₀ n) (S₀ n) ∧ e.right (a₀ n))
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes P₀ a₀) z (F z))
    (hz : z ∈ outlet (1-e.loss)) :
    Joint (fun n w => e.chart (P₀ n) (S₀ n) (a₀ n) (w + (a₀ n)⁻¹)) z (g z) := by
  have hh := frames e.valid (Ω := S₀) (F := P₀) (a₀ := a₀) (i₀ := fun _ => 1)
    (hs.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,Or.inl rfl⟩)
  have he := germ_moving h hu (C₀ := 1-e.loss) ⟨ht,Eventually.of_forall fun _ => by linarith⟩ hh hp
  obtain ⟨G,Z,m,_,hr,hm,hZ⟩ := he.repeller hp
  have hc : Canonical e F U G := ⟨hr,m,Z,hZ⟩
  rw [b.unique hc h.base hu hz]
  exact (hm z hz).limit

theorem StageLimit.local_joint (h : StageLimit f₀ g S) {T : ℕ → ℂ}
    (ht : Tendsto T atTop (𝓝 a)) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (fun n => (f₀ n).baseMap (T n)) z (g z) := by
  have hb := h.base _ (h.based.contains hz)
  have hw := (Stage.growing h.large).comp (index_limit (x := z))
  have hm := ht.comp (index_limit (x := z))
  have hv := ((tendsto_const_nhds (x := (1296:ℝ))).div_atTop hw).mul hm.norm
  rw [zero_mul] at hv
  have hx : Tendsto (fun p : ℕ × ℂ => (f₀ p.1).baseMap (T p.1) p.2 -
      (f₀ p.1).baseMap 0 p.2) (AnalyticMotion.along z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [index_limit.eventually (Stage.room h.large),
      hw.eventually (eventually_ge_atTop (‖a‖+1)),
      hm.norm.eventually (gt_mem_nhds (lt_add_one _)),
      point_limit.eventually (isOpen_ball.eventually_mem hz)] with p hr hu ht' hz'
    rw [← dist_eq_norm]
    exact hr.variation (mem_ball_zero_iff.mpr (lt_of_lt_of_le ht' hu)) hz'
  simpa only [Joint,sub_add_cancel,zero_add] using hx.add hb.limit

theorem StageLimit.rotated (h : StageLimit f₀ g S) (ht : Tendsto a₀ atTop (𝓝 0))
    (a : ℂ) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (changes (fun n => (f₀ n).baseMap (a + a₀ n)) a₀) z (g z) := by
  have hu := ((turn_deriv 0).continuousAt.tendsto.comp ht).comp (index_limit (x := z))
  rw [turn_jet.2.1] at hu
  have he := hu.mul (point_limit (x := z))
  rw [one_mul] at he
  exact (h.local_joint ((tendsto_const_nhds (x := a)).add ht) hz).eval
    (u := Prod.fst) index_limit he

end LeanLibrary.EscapePaths
