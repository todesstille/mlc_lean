module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopExits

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


theorem base_large_norm (hz : 12 < ‖z‖) : runsAway Q₀ z := by
  have hh (n : ℕ) : ‖z‖ + n ≤ ‖Q₀^[n] z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      let y := Q₀^[n] z
      have hy : 12 < ‖y‖ := hz.trans_le ((le_add_of_nonneg_right
        (Nat.cast_nonneg (α := ℝ) n)).trans ih)
      have hs := norm_sub_norm_le (y^2/4) y
      rw [norm_div,norm_pow,norm_sub_rev] at hs
      norm_num at hs
      rw [iterate_succ_apply',base_formula,Nat.cast_succ]
      change ‖z‖ + (n+1:ℝ) ≤ ‖y-y^2/4‖
      change ‖z‖ + n ≤ ‖y‖ at ih
      nlinarith
  exact tendsto_atTop_mono hh (tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem unbounded_superlevel (h : AnalyticOnNhd ℂ F univ) (hz : R < ‖F z‖) (M : ℝ) :
    ∃ y, M < ‖y‖ ∧ JoinedIn {w | R < ‖F w‖} z y := by
  let V := {w | R < ‖F w‖}
  let U := connectedComponentIn V z
  have ho : IsOpen V := isOpen_lt continuous_const (continuousOn_univ.mp h.continuousOn).norm
  have hu : IsOpen U := ho.connectedComponentIn
  have hi : z ∈ U := mem_connectedComponentIn hz
  have hp := hu.isConnected_iff_isPathConnected.mp
    (show IsConnected U from ⟨⟨_,hi⟩,isPreconnected_connectedComponentIn⟩)
  have he : U ⊆ V := connectedComponentIn_subset _ _
  by_contra! hn
  have hb : Bornology.IsBounded U := (show Bornology.IsBounded (closedBall (0:ℂ) M) from isBounded_closedBall).subset fun y hy =>
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun h' => hn y h' ((hp.joinedIn z hi y hy).mono he))
  refine hz.not_ge (Complex.norm_le_of_forall_mem_frontier_norm_le hb
    ((h.differentiableOn.mono (subset_univ (closure U))).diffContOnCl) ?_ (subset_closure hi))
  intro w hw
  by_contra! hw'
  have hc : IsPreconnected (insert w U) := isPreconnected_connectedComponentIn.subset_closure
    (subset_insert w _) (insert_subset hw.1 subset_closure)
  have hm := hc.subset_connectedComponentIn (mem_insert_of_mem w hi) (insert_subset
    (show w ∈ V from hw') he) (mem_insert w _)
  exact hw.2 (hu.interior_eq.symm ▸ (show w ∈ U from hm))

end LeanLibrary.EscapePaths
