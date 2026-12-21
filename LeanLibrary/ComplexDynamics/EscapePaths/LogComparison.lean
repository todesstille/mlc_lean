module

public import LeanLibrary.ComplexDynamics.EscapePaths.ShiftAnalytic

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


/-- Small variation of the projection controls all changes of the
logarithm on a connected set, independently of its sheet. -/
theorem log_variation (he : 0 < ε) :
    ∃ δ > 0, ∀ {K : Set ℂ} {X Y : ℂ → ℂ},
      IsPreconnected K → ContinuousOn X K → ContinuousOn Y K →
      (∀ u ∈ K, ‖target (X u) / target (Y u) - 1‖ < δ) →
      ∀ w ∈ K, ∀ z ∈ K, ‖(X z-X w)-(Y z-Y w)‖ < ε := by
  obtain ⟨A,R,hA⟩ := local_log (one_ne_zero : (1:ℂ) ≠ 0)
  have hc := (hA.hol _ (mem_closedBall_self hA.pos.le)).continuousAt
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (closedBall_mem_nhds (1:ℂ) hA.pos)
      (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos he))))
  refine ⟨δ,hd,?_⟩
  intro K X Y hK hX hY hs w hw z hz
  let T (u : ℂ) := target (X u - Y u)
  have ht (u) (hu : u ∈ K) : T u ∈ closedBall 1 R ∧ dist (A (T u)) (A 1) < ε/2 := by
    apply hδ
    rw [mem_ball,dist_eq_norm]
    unfold T
    rw [target_div]
    exact hs u hu
  obtain ⟨m,hm⟩ := target_diff (hA.right _ (ht _ hw).1).symm
  have hh : EqOn (fun u => X u - Y u) (fun u => A (T u)+m) K := by
    have hc' : ContinuousOn T K := target_cont.comp_continuousOn (hX.sub hY)
    refine equal_lifts hK hw (hX.sub hY)
      ((hA.hol.continuousOn.comp hc' (fun u hu => (ht u hu).1)).add continuousOn_const)
      (fun u hu => ?_) hm
    rw [target_shift,hA.right _ (ht u hu).1]
  have hh₁ : ∀ u ∈ K, X u-Y u = A (T u)+m := fun _ h => hh h
  rw [show (X z-X w)-(Y z-Y w) = (X z-Y z)-(X w-Y w) by ring,hh₁ z hz,hh₁ w hw,
    add_sub_add_right_eq_sub,← dist_eq_norm]
  exact (dist_triangle_right _ _ (A 1)).trans_lt (by linarith [(ht z hz).2,(ht w hw).2])

end LeanLibrary.EscapePaths
