module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortSheet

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


theorem left_collapse (h : Repeller g Y L)
    (ht : Tendsto (fun n : ℕ => Y (w-n)) atTop (𝓝 0)) (v : ℂ) :
    Tendsto (fun n : ℕ => Y (v-n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => 2 * ‖Y (w-n)‖) atTop (𝓝 0)
    by simpa using ht.norm.const_mul 2)
  filter_upwards [h.toChart.disks w,outlet_left L w,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (128*dist v w))] with n hn hs hx
  have hh : v-n ∈ ball (w-n) ((1/64)*((n:ℝ)/2)) := by
    rw [mem_ball,dist_sub_right]
    linarith
  have he := omitted hn (D := {(0:ℂ)}ᶜ) (fun _ hz => (h.omits _ (hs hz)).1)
    (show (0:ℂ) ∉ ({(0:ℂ)}ᶜ) by simp) le_rfl hh
  have hu := dist_triangle (Y (v-n)) (Y (w-n)) 0
  simp only [dist_zero_right] at hu he
  linarith [norm_nonneg (Y (w-n))]

theorem StageLimit.outgoing_back (h : StageLimit f₂ g₂ S₂) (hp : ParentGerm f₂ g)
    (hb : Based g S) (ht : OutletLimit f₂ Y) (v : ℂ) :
    Tendsto (fun n : ℕ => Y (v-n)) atTop (𝓝 0) := by
  obtain ⟨Z,hZ,⟨w,hw⟩,hz⟩ := h.repeller hp hb
  have hl := (left_collapse hZ hw (v+1)).div_const criticalValue
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [outlet_center (-e.loss) v] with n hn
  rw [add_sub_right_comm]
  exact tendsto_nhds_unique (hz 0 _ hn.1) (ht 0 _ hn.1)

theorem inlet_mark (r : MarkedStrip.Parametrization g U) :
    normalizeValue g 1 = outValue U 1 := by
  rw [normalizeValue,mul_one,outValue,← r.add 1 (by change 1 ≤ (1:ℂ).re; simp),r.marked]

theorem calibrated_charts (hy : Repeller g Y (1-e.loss))
    (hu : MarkedStrip.Parametrization g U)
    (hd : ball (0:ℂ) (27/8) ⊆ D) (he : EqOn F (normalizeValue g) (ball 0 (27/8)))
    (hs : Sheet F D) (h₀ : Drift F (normalizedCoeff g))
    (h₁ : OutSector F (outValue Y) (outlet (-e.loss)) (normalizedCoeff g))
    (h₂ : ∀ w, Tendsto (fun n : ℕ => outValue Y (w-n)) atTop (𝓝 0)) :
    PassageCharts F D (outValue Y) (outValue U) (-e.loss) (normalizedCoeff g) := by
  have hh := out_chart hy
  rw [show 1-e.loss-1 = -e.loss by ring] at hh
  exact ⟨calibrated_pair hy hu hd he,hs.regular_cover,hs.fixed,
    (he (show (1:ℂ) ∈ ball 0 (27/8) by norm_num)).trans (inlet_mark hu),
    inlet_injective hu,fun _ hz => inlet_ne hu hz,inlet_analytic hu,
    hh.injective,hh.regular,h₁,h₀,h₂⟩

end LeanLibrary.EscapePaths
