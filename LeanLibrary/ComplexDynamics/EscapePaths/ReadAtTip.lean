module

public import LeanLibrary.ComplexDynamics.EscapePaths.FastRead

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


/-- The extra iterate is only taken near a fixed incoming point. In
particular, no claim of continuation across the central tip is used. -/
def SecondAt (G Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) (a z v : ℂ) :=
  Flow (a,z) Vₙ v ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
    G p.1 (B p.1 p.2.1,Vₙ p.1 p.2) = Uₙ p.1 (p.2.1,p.2.2+1)

def InverseAt (H Vₙ : ℕ → ℂ × ℂ → ℂ) (s a z v : ℂ) :=
  Flow (a,z) Vₙ v ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
    H p.1 (p.2.1,Vₙ p.1 p.2) = turn p.2.1 * target (s*p.2.2)

theorem FastRead.at_tip (h : FastRead G Wₙ Tₙ Uₙ B B₁ s L)
    (hs : s = 1 ∨ s = -1) (hm : MovingSection G Tₙ E B k Z V Zₙ)
    (hp : TipMotion (tipProjection Z s c) V (projectedSection Zₙ s B₁) E E₁ B)
    (hz : z ∈ inlet) (hv : v ∈ V) (hw : Z v ∈ outlet L)
    (ht : SecondAt G Uₙ Vₙ B a z v) :
    InverseAt Wₙ (insertAt (projectedSection Zₙ s B₁) Vₙ) s a z (tipProjection Z s c v) := by
  have hx := phase_flow a z
  have hh := hx.pair ht.1
  have hh' := hx.apply ht.1 (hm.chart a _ hv)
  have hc : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1,Zₙ p.1 (p.2.1,Vₙ p.1 p.2),p.2.2+1))
      (atTop ×ˢ 𝓝 (a,z)) (atTop ×ˢ 𝓝 (a,Z v,z+1)) :=
    tendsto_fst.prodMk (hx.lim.prodMk_nhds (hh'.lim.prodMk_nhds
      ((continuousAt_snd.tendsto.comp tendsto_snd).add_const 1)))
  have hflow := hx.apply ht.1 (hp.chart a _ hv)
  refine ⟨hflow,?_⟩
  have hz' : z+1 ∈ inlet := by simpa using inlet_succ hz 1
  filter_upwards [hh.eventually (hm.steps a _ hv),ht.2,
    hc.eventually (h a _ hw _ hz' (k+1))] with p h₁ h₂ h₃
  have he : (frozen G p.1 (B p.1 p.2.1))^[k] (Tₙ p.1 (p.2.1,Zₙ p.1 (p.2.1,Vₙ p.1 p.2))) =
      Vₙ p.1 p.2 := h₁.1
  have hu := h₃ (by rw [iterate_succ_apply',he]; exact h₂)
  simpa only [Nat.cast_one,insertAt,projectedSection] using
    hu.trans (congrArg (turn p.2.1 * ·) (by simpa using signed_shift hs p.2.2 1))

end LeanLibrary.EscapePaths
