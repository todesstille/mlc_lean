module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateOverlap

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


def secondCone (B : ℕ → ℂ → ℂ) (Zₙ : ℕ → ℂ × ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  4-turn (B n p.1)*target (Zₙ n p)

theorem secondCone_hol (hb : AnalyticAt ℂ (B n) t)
    (hz : AnalyticAt ℂ (Zₙ n) (t,z)) :
    AnalyticAt ℂ (secondCone B Zₙ n) (t,z) :=
  analyticAt_const.fun_sub (((turn_jet.1 _ (mem_univ _)).comp
    (hb.comp (f := Prod.fst) (x := (t,z)) analyticAt_fst)).fun_mul
    ((target_analytic _).comp hz))

theorem secondCone_close (he : 0 < ε) :
    ∃ M : ℝ, ∀ b z : ℂ, ‖turn b‖ < 2 → z.im < -M →
      ‖(4-turn b*target z) - 4‖ < ε := by
  refine ⟨-(Real.log (ε/2)/(2*Real.pi)),fun b z hb hz => ?_⟩
  have hh : ‖target z‖ < ε/2 := by
    rw [target_norm,← Real.lt_log_iff_exp_lt (by positivity : 0 < ε/2)]
    rw [neg_neg] at hz
    linarith [(lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hz]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  exact (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)).trans_lt (by linarith)

theorem Gate.base_cone (h : Gate Uₙ Wₙ Zₙ B Rₙ baseExterior E₁ s v H₀ ρ L)
    (hu : SmallMiddle Uₙ Rₙ) (htop : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop)
    (hρ : ρ ≤ 1/32) (hpos : 0 < ρ) :
    TraceCone (secondCone B Zₙ) (1/16) 4 (returnTest s E₁) (fun n t => baseExterior n (B n t)) := by
  intro ε he
  obtain ⟨M,hm⟩ := secondCone_close he
  obtain ⟨C,hC,hc⟩ := h.high hu htop (show ρ ≤ 1/8 by linarith) le_rfl hpos M
  obtain ⟨H,hH,hh⟩ := steep_shift (show (0:ℝ) < 1/8 by norm_num) (max C 0) 1
  refine ⟨H,(le_max_right ..).trans_lt hH,fun a => ?_⟩
  have ht := ((turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp (h.phase a)).norm
  rw [turn_jet.2.1,norm_one] at ht
  filter_upwards [h.window a,h.hol a,hc a,ht.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
    with p hw hb hd hp z hz
  have hx : z+1 ∈ steep (1/8) C :=
    steep_mono le_rfl (le_max_left C 0) (by simpa using hh z (by norm_num;exact hz))
  have hy := steep_subset (show (1:ℝ)/8 ≤ 1 by norm_num) (steep_mono le_rfl hC.le hx)
  refine ⟨secondCone_hol hb (hw.extension z hy),hm _ _ hp (hd _ hx),fun ht => ?_⟩
  simp only [secondCone]
  rw [base_test,base_swap,← base_test]
  exact hw.cone_read z hy ht

end LeanLibrary.EscapePaths
