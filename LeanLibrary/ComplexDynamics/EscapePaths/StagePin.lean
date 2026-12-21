module

public import LeanLibrary.ComplexDynamics.EscapePaths.PinnedGate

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


/-- Select the log at the outgoing end before descending to the parent.
Only the two germ limits are used. This avoids reselecting a subsequence
after paths for infinitely many inverse sheets have been constructed. -/
theorem StageLimit.pin (h : StageLimit f₂ g₂ S₂) (hp : ParentGerm f₂ F)
    (hb : Based F S) (hs : Slanted e ρ L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ PinnedGate (f₂ ∘ φ) ρ := by
  obtain ⟨U,hu,hi⟩ := h.inlet hp hb
  obtain ⟨Wₙ,Zₙ,v,M,_,hg⟩ := h.gate hs hi (inlet_ne hu (by change 0 < (1:ℂ).re; simp))
  obtain ⟨Y,hY,_,hy⟩ := h.repeller hp hb
  have ht := Stage.exit_shift h.large
  let B₂ := fun n => (f₂ n).flight
  let B := fun n => (f₂ n).angle
  have hw : (↑(-e.loss-1-1) : ℂ) ∈ outlet (-e.loss-1) := by
    change (↑(-e.loss-1-1) : ℂ).re < -e.loss-1
    rw [ofReal_re];exact sub_one_lt _
  have hh : outlet (-e.loss-1) ⊆ outlet (-e.loss) :=
    fun z hz => lt_trans (show z.re < -e.loss-1 from hz) (sub_one_lt (-e.loss))
  have hf : ProjectedFlow (atFlight Wₙ B₂) (outlet (-e.loss-1)) (outValue Y) 0 := by
    refine ⟨fun z hz => (hg.exit_eq ht (hh hz) 0).mono fun _ hv => hv.1,fun z hz => ?_⟩
    have ha := (Flow.cast (hg.phase 0) (hg.hol 0) z).lim
    have hc := (hy 0 z (hh hz)).div ((turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp ha)
      (show turn 0 ≠ 0 from Complex.exp_ne_zero _)
    rw [turn_jet.2.1,div_one] at hc
    refine hc.congr' ?_
    filter_upwards [hg.exit_eq ht (hh hz) 0] with p ha'
    exact (div_eq_iff (show turn (B p.1 p.2.1) ≠ 0 from Complex.exp_ne_zero _)).mpr
      (ha'.2.1.symm.trans (mul_comm ..))
  obtain ⟨u,φ,hφ,hv,_⟩ := (hg.exit_tilt ht).extract hs.pos hf hw
    (out_small hY (by rw [show 1-e.loss-1 = -e.loss by ring];exact hh hw)).1
  refine ⟨φ,hφ,Wₙ ∘ φ,Zₙ ∘ φ,v,M,?_,_,hw,u,hv⟩
  simp only [comp_apply,h.orientation]
  exact hg.along hφ.tendsto_atTop

theorem StageLimit.prepare_logs (h : StageLimit f₂ g₂ S₂) (hp : ParentGerm f₂ F)
    (hb : Based F S) (hs : Slanted e ρ L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ PinnedGate (f₂ ∘ φ) ρ ∧ ∃ c, OffsetLimit (f₂ ∘ φ) c := by
  obtain ⟨φ,hφ,hg⟩ := h.pin hp hb hs
  have hc := h.along hφ.tendsto_atTop
  obtain ⟨c,_,ψ,hψ,ho⟩ := Stage.extract_offset hc.large
  exact ⟨φ ∘ ψ,hφ.comp hψ,hg.along hc hψ.tendsto_atTop,c,ho⟩

end LeanLibrary.EscapePaths
