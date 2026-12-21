module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateBand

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


def nextAperture (r : ℝ) : ℝ := aperture r/2

theorem nextAperture_pos (hr : 0 < r) : 0 < nextAperture r := half_pos (aperture_pos hr)

theorem steep_next_two (hρ : 0 < ρ) (L : ℝ) :
    ∃ C > max L 0, ∀ z ∈ steep (ρ/2) C, z+1+1 ∈ steep ρ L := by
  obtain ⟨C,hC,hc⟩ := steep_shift hρ (max L 0) 2
  exact ⟨C,hC,fun z hz => steep_mono le_rfl (le_max_left L 0) (by
    simpa [add_assoc,one_add_one_eq_two] using hc z hz)⟩

theorem Gate.trace_cone (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hu : SmallMiddle Uₙ Rₙ) (htop : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop)
    (hp : TraceCone Yₙ r w (returnTest η₀ E) E)
    (hs : η₀ = 1 ∨ η₀ = -1) (j : ℤ)
    (hr : 0 < r) (hr' : r ≤ 1) (hρ : ρ ≤ aperture r) (hpos : 0 < ρ) :
    TraceCone (visitGate B Zₙ Yₙ η₀ j) (nextAperture r) w
      (returnTest s E₁) (fun n t => E n (B n t)) := by
  intro ε he
  obtain ⟨H,_,hh⟩ := hp ε he
  obtain ⟨M,_,hm⟩ := nested_threshold hr H L η₀ hs j 0
  have ha : aperture r ≤ 1/8 := by unfold aperture; linarith
  obtain ⟨C,hC,hc⟩ := h.high hu htop hρ ha hpos M
  obtain ⟨N,hN,hn⟩ := steep_next_two (aperture_pos hr) C
  refine ⟨N,(le_max_right ..).trans_lt hN,fun a => ?_⟩
  have ht := (tendsto_fst.prodMk (h.phase a)).eventually (hh 0)
  filter_upwards [h.window a,h.hol a,ht,hc a] with p hw hb hl hd z hz
  have hx := hn z hz
  have hx' := steep_mono le_rfl hC.le hx
  have hu' := steep_subset (show aperture r ≤ 1 by linarith) hx'
  have hc' := hm _ (hd _ hx) (hw.side_tilt _ hρ ha _ hx')
  obtain ⟨hz',hv,ht'⟩ := hl _ hc'.1
  refine ⟨visitGate_hol hb (hw.extension _ hu') hz',hv,fun htest => ht' ?_⟩
  exact hw.query_cone hu' hs j htest

end LeanLibrary.EscapePaths
