module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateInlet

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


def Tilted (X : ℂ → ℂ) (V : Set ℂ) (ρ L : ℝ) :=
  ∀ z ∈ V, |(X z).re| ≤ L + 4*ρ*|(X z).im|

theorem tilt_limit {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → ℂ}
    (h : Tendsto f l (𝓝 z)) (ht : ∀ᶠ i in l, |(f i).re| ≤ L + 4*ρ*|(f i).im|) :
    |z.re| ≤ L + 4*ρ*|z.im| :=
  le_of_tendsto_of_tendsto (continuous_re.continuousAt.tendsto.comp h).abs
    (((continuous_im.continuousAt.tendsto.comp h).abs.const_mul (4*ρ)).const_add L) ht

theorem Gate.incoming_tilt (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (htop : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop)
    (hf : ∀ z ∈ inlet, ∀ a, Flow (a,z) Wₙ (X z)) : Tilted X inlet ρ L := by
  intro z hz
  have ht := (hf _ hz 0).lim.comp
    (show Tendsto (fun p : ℕ × ℂ => (p.1,p.2,z)) (nearby 0) (atTop ×ˢ 𝓝 ((0:ℂ),z))
      from tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  apply tilt_limit ht
  filter_upwards [h.window 0,(htop 0).eventually (eventually_gt_atTop z.re)] with p hp hv
  exact hp.tilt _ ⟨hz,by rw [sub_zero]; exact hv⟩

theorem side_of_neg (hs : s = 1 ∨ s = -1) (hz : z.im < -r) (j : ℤ) :
    s*z+j ∈ side (-s) r := by
  change r < (-s*(s*z+j)).im
  rcases hs with rfl|rfl <;> simp <;> linarith

theorem cone_of_tilt (hρ : ρ ≤ aperture r) (hp : 0 < ρ) (hr : 0 < r)
    (hs : s = 1 ∨ s = -1) (j : ℤ) (L H₀ : ℝ) :
    ∃ B > 0, ∀ z : ℂ, z.im < -B → |z.re| ≤ L + 4*ρ*|z.im| →
      s*z+j ∈ steepSide (-s) r H₀ := by
  obtain ⟨B,hB,hh⟩ := nested_threshold hr H₀ L s hs j 0
  refine ⟨B,hB,fun z hz ht => ?_⟩
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl|rfl <;> simp
  have hm := hh z hz (ht.trans (by gcongr;linarith))
  exact (steepSide_iff hs' (side_of_neg hs (show z.im < -0 by linarith) j)).mpr hm.1

end LeanLibrary.EscapePaths
