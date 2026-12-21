module

public import LeanLibrary.ComplexDynamics.EscapePaths.StripGap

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


variable {Uₙ : ℕ → ℂ × ℂ → ℂ} {Rₙ : ℕ → ℂ → ℝ}

/-- Passage strips, normalized with the marked point at time zero. -/
structure PassageBand (U : ℂ → ℂ) (Uₙ G : ℕ → ℂ × ℂ → ℂ)
    (B : ℕ → ℂ → ℂ) (Rₙ : ℕ → ℂ → ℝ) : Prop where
  input : ∀ a, RootFamily a U inlet Uₙ
  small : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 0)
  large : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop
  strip : ∀ a, ∀ᶠ p in nearby a, AbelBand (frozen G p.1 (B p.1 p.2))
    (frozen Uₙ p.1 p.2) (Rₙ p.1 p.2)

def SmallMiddle (Uₙ : ℕ → ℂ × ℂ → ℂ) (Rₙ : ℕ → ℂ → ℝ) :=
  ∀ ε > 0, ∃ L > 1, ∀ a, ∀ᶠ p in nearby a,
    ∀ z ∈ insideBand (Rₙ p.1 p.2) L, ‖Uₙ p.1 (p.2,z)‖ < ε

/-- Only the Abel equation and one incoming sample are needed. In
particular, the estimate holds without any cut on imaginary height. -/
theorem PassageBand.middle (h : PassageBand U Uₙ G B Rₙ)
    (hu : InletDecay U) (hg : RootFamily 0 F D G) (hd : Drift F A₀)
    (hD : IsOpen D) (h₀ : (0:ℂ) ∈ D) (hF : AnalyticOnNhd ℂ F D) :
    SmallMiddle Uₙ Rₙ := by
  intro ε hε
  obtain ⟨r,hr,L,hL,hh⟩ := hg.circle hd hD h₀ hF hε
  obtain ⟨M,_,hm⟩ := hu
  obtain ⟨t,ht⟩ := exists_gt (max L (M/r))
  have hl := (le_max_left ..).trans_lt ht
  have hp := zero_lt_one.trans (hL.trans hl)
  have hv : (t:ℂ) ∈ inlet := by simpa [inlet] using hp
  have hu' := hm _ hv
  rw [norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu'
  have hn : ‖U t‖ < r := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_comm r]
    exact hu'.trans_lt ((div_lt_iff₀ hr.1).mp ((le_max_right ..).trans_lt ht))
  refine ⟨L,hL,?_⟩
  intro a
  have he := ((h.input a).limit _ hv).comp (show Tendsto
    (fun p : ℕ × ℂ => (p.1,p.2,(t:ℂ))) (nearby a) (atTop ×ˢ 𝓝 (a,(t:ℂ))) from
      tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  filter_upwards [h.strip a,(tendsto_fst.prodMk (h.small a)).eventually hh,
    (h.large a).eventually (eventually_gt_atTop (t+L)),he.norm.eventually (gt_mem_nhds hn)]
      with p hb hx hw ha z hz
  have hw' : (t:ℂ) ∈ insideBand (Rₙ p.1 p.2) L := by
    change t + L < Rₙ p.1 p.2 at hw
    exact ⟨hl,lt_sub_iff_add_lt.mpr hw⟩
  exact (hb.confined hL hx hw' ha _ hz).trans hr.2

end LeanLibrary.EscapePaths
