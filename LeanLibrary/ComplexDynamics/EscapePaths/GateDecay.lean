module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateSupply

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


theorem Gate.middle (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hu : SmallMiddle Uₙ Rₙ) (M : ℝ) :
    ∃ C > 1, ∀ a, ∀ᶠ p in nearby a, ∀ z ∈ insideBand (Rₙ p.1 p.2) C,
      (Wₙ p.1 (p.2,z)).im < -M := by
  obtain ⟨C,hC,hh⟩ := hu (Real.exp (2*Real.pi*(-M))/2) (by positivity)
  refine ⟨C,hC,fun a => ?_⟩
  have he := ((turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp (h.phase a)).norm
  rw [turn_jet.2.1,norm_one] at he
  filter_upwards [h.window a,hh a,he.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with p hp hs ht z hz
  have hx : z ∈ insideBand (Rₙ p.1 p.2) 0 :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hb : ‖frozen Uₙ p.1 p.2 z‖ < _ := hs z hz
  rw [← hp.target_eq _ hx,norm_mul] at hb
  apply target_below
  change (1:ℝ)/2 < ‖turn (B p.1 p.2)‖ at ht
  change ‖turn (B p.1 p.2)‖ * ‖target (Wₙ p.1 (p.2,z))‖ < _ at hb
  nlinarith [norm_nonneg (target (Wₙ p.1 (p.2,z)))]

theorem Gate.high (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hu : SmallMiddle Uₙ Rₙ) (hr : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop)
    (hρ : ρ ≤ κ₀) (hk : κ₀ ≤ 1/8) (hp : 0 < ρ) (M : ℝ) :
    ∃ C > H₀, ∀ a, ∀ᶠ p in nearby a, ∀ z : ℂ, z+1 ∈ steep κ₀ C →
      (Zₙ p.1 (p.2,z)).im < -M := by
  obtain ⟨C,hC,hd⟩ := h.middle hu (4*M)
  obtain ⟨T,_,ht⟩ := displaced_steep (hp.trans_le hρ) (C+2) H₀
  obtain ⟨H,hH⟩ := exists_gt (max H₀ T)
  have he := (le_max_left _ _).trans_lt hH
  refine ⟨H,he,fun a => ?_⟩
  filter_upwards [h.window a,hd a,(hr a).eventually (eventually_gt_atTop (2*C+1))]
    with p hw hW hl z hz
  have hx := (le_max_right _ _).trans_lt hH
  let w := displaced (C+2) (z+1) - 1
  have hh : w+1 ∈ steep κ₀ H₀ := by
    rw [show w+1 = displaced (C+2) (z+1) by simp [w]]
    exact ht _ (by linarith [hz.1])
  have hr' : w.re = C+1 := by rw [show w = _ from rfl,sub_re,displaced_re,one_re]; ring
  have hb : w ∈ insideBand (Rₙ p.1 p.2) C := by
    change 2*C+1 < Rₙ p.1 p.2 at hl
    exact ⟨by linarith,by linarith⟩
  have hi := hW _ hb
  have hc := hw.agree w ⟨by linarith,by linarith [hb.2]⟩
    (steep_subset (by linarith : κ₀ ≤ 1) hh)
  rw [hc] at hi
  obtain ⟨hn,hs⟩ := hw.relative κ₀ hρ hk z w (steep_mono le_rfl he.le hz) hh
    (by simp [w,displaced_im])
  rw [abs_of_neg hn] at hs
  linarith [neg_le_abs (Zₙ p.1 (p.2,w)).im]

end LeanLibrary.EscapePaths
