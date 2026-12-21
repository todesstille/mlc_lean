module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginAgreement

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

theorem OriginLimit.transfer (h : OriginLimit f₄ g S) (s : Sheet F D) (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)),
      G p.1 p.2 = (f₄ p.1).localAction p.2) :
    deriv F 0 = 1 ∧ Drift F (normalizedCoeff g) := by
  have hh := h.matching s b he
  exact ⟨hh.deriv_eq.trans (normalized_unit h.based),(normalized_drift h.based).congr hh.symm⟩

theorem OriginLimit.arc (h : OriginLimit f₄ g S) (s : Sheet F D)
    (d : DisksAt F D 1) (b : Family F D G) (he : OriginMatches f₄ G) :
    ∃ q, InvariantArc F D q slow ∧ Injective q := by
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists h.based.base
  exact ⟨_,actual_arc s d h.based (h.matching s b he) hu,input_injective hu⟩

def children (f : ℕ → Origin o) : ℕ → Stage o 1 := fun n => (f n).child

theorem OriginLimit.fits (hp : OriginLimit f₄ g S)
    (hc : StageLimit (children f₄) g₂ S₂) (h : OriginMap f₄ F D G) :
    Fitting (children f₄) G := by
  intro a
  filter_upwards [tendsto_fst.eventually
    (hp.agreement h.sheet h.disks h.family h.matching zero_le_one
      (by norm_num : (0:ℝ) ≤ 2) (by norm_num)),
    (Stage.angle_zero hc.large a).eventually (closedBall_mem_nhds _ zero_lt_one)]
      with p hn hx z hz
  change _ = (f₄ p.1).child.parentMap _
  rw [Origin.child_action]
  exact hn (show ((children f₄ p.1).angle p.2,z) ∈ _ ×ˢ _ from ⟨hx,hz⟩)

theorem OriginLimit.motion (hp : OriginLimit f₄ g S)
    (hc : StageLimit (children f₄) g₂ S₂) (h : OriginMap f₄ F D G)
    (hoff : OffsetLimit (children f₄) c)
    (hu : AnalyticOnNhd ℂ U (outlet (-o.loss))) (hi : InjOn U (outlet (-o.loss)))
    (hb : ∀ w ∈ outlet (-o.loss), ‖U w‖ ≤ 27/10)
    (ht : OutletLimit (children f₄) U) :
    MovingOutlet U (outlet (-o.loss)) G (fun n => (f₄ n).escapingSet)
      (fun n => (children f₄ n).escapingSet) (fun n => (children f₄ n).repelling)
      (fun n => (children f₄ n).angle) (fun n => (children f₄ n).offset)
      (children f₄ 0).direction c := by
  have ho : IsOpen (outlet (-o.loss)) := isOpen_lt continuous_re continuous_const
  rw [← (show (fun n => (children f₄ n).parentExternal) = (fun n => (f₄ n).escapingSet)
    from funext fun n => (f₄ n).escape)]
  refine hc.outlet_motion hoff ho hu hi ht ?_
  intro w hw
  filter_upwards [hp.agree_near h.sheet h.disks h.family h.matching 0 (mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (hb w hw) (by norm_num : (27:ℝ)/10 < 27/8)))] with p hx
  rwa [children,Origin.child_action]

end LeanLibrary.EscapePaths
