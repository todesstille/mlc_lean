module

public import LeanLibrary.ComplexDynamics.EscapePaths.ExitInverse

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


/-- Only the outgoing logarithm actually selected by the moving panel is needed.
All allowed choices with the tilt bound give regular second preimages. -/
theorem SecondPassage.exit (h : SecondPassage F D G Uₙ Wₙ Zₙ Yₙ B Rₙ E E₁ s η₀ r X g w m₁ R)
    (hg : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀) (hx : OutLog Y Λ Wₙ B₂ K₀ ρ L)
    (hi : η₀ = 1 ∨ η₀ = -1) (hr : 0 < r) (hρ : ρ ≤ aperture r) (hp : 0 < ρ)
    (he : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, z+1 ∈ outlet (K₀-1) → ‖Y (z+1)‖ < δ →
      let u := g (η₀*Λ (z+1))
      u ∈ D ∧ F u = Y (z+1) ∧ u ∈ ball w ε ∧
        ∀ a, SecondAt G Tₙ (atFlight (visitGate B Wₙ Yₙ η₀ (-m₁)) B₂) B a z u := by
  obtain ⟨T,hs⟩ := h.branch
  obtain ⟨M,hM,hm⟩ := h.source.near he
  obtain ⟨N,hN,hn⟩ := cone_of_tilt hρ hp hr hi (-m₁) L R
  obtain ⟨J₀,hJ,hj⟩ := cone_of_tilt hρ hp hr hi (-m₁) L M
  refine ⟨Real.exp (2*Real.pi*(-max T (max N J₀))),Real.exp_pos _,fun z hz hy => ?_⟩
  have heq := hx.fixed.projects _ hz
  have hb := target_below (r := max T (max N J₀)) (z := Λ (z+1)) (by rwa [heq])
  have hb := And.intro (hb.trans_le (neg_le_neg (le_max_left ..)))
    (And.intro (hb.trans_le (neg_le_neg ((le_max_left ..).trans (le_max_right ..))))
      (hb.trans_le (neg_le_neg ((le_max_right ..).trans (le_max_right ..)))))
  have hd := side_of_neg hi hb.1 0
  rw [Int.cast_zero,add_zero] at hd
  have ha := hn _ hb.2.1 (hx.tilt _ hz)
  have hc := hj _ hb.2.2 (hx.tilt _ hz)
  have hh := h.read _ ha 0
  rw [Int.cast_neg,neg_add_cancel_right] at hh
  have hu : z+1 ∈ outlet K₀ := lt_trans (show (z+1).re < K₀-1 from hz) (sub_one_lt _)
  refine ⟨hs.inside hd,?_,hm _ (steepSide_deep hM.le hs.sign hc).1 _
    (by rw [Int.cast_neg]; exact hh.1),fun a => ?_⟩
  · rw [hs.right _ hd,← mul_assoc,show η₀*η₀ = 1 by rcases hi with rfl|rfl <;> simp,one_mul,heq]
  exact hg.exit_inverse ht hi (-m₁) hu (hx.flow _ hz a) (by rw [Int.cast_neg];exact hh)

end LeanLibrary.EscapePaths
