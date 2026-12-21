module

public import LeanLibrary.ComplexDynamics.EscapePaths.UpperAttachments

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


/-- The first lower return now has a marked connected sheet, both
oriented end charts, and an external motion, without assuming a loop. -/
theorem OriginLimit.lower_loop (h : OriginLimit f₅ F S)
    (hc : StageLimit (children f₅) g₂ S₂) (hoff : OffsetLimit (children f₅) c) :
    let f := children f₅
    let G := extended f (originExtended f₅ baseAction)
    ∃ g D b C, StageMap f g D G ∧ BoundaryLoop D b ∧
      LogMotion (fun n => (f n).escapingSet) b C ∧
      ((f 0).direction = 1 → EndCharts g D) ∧
      ((f 0).direction = -1 → EndCharts (mirror g) (flip D)) := by
  obtain ⟨g,D,b,hm,hb,hl,ha⟩ := h.attached
  obtain ⟨Y,U,_,_,ho,hx,hj,hp⟩ := h.transition hc hm hoff
  obtain ⟨q,hq,hi⟩ := h.arc hm.sheet hm.disks hm.family hm.matching
  obtain ⟨hu,hd⟩ := h.transfer hm.sheet hm.family hm.matching
  obtain ⟨b₁,C,hb₁,hC,_⟩ := ho.from_attachments hj hq hi hm.sheet hd (hu ▸ one_ne_zero)
    hb hm.family hm.reads hl.motion hl.meets ha hx.sector
  obtain ⟨_,hs,h₁,h₂⟩ := hp hb₁
  exact ⟨_,_,_,_,hs,⟨hb₁.cont,hb₁.shift,
    fun t hz => hb₁.outside t (connectedComponentIn_subset _ _ hz)⟩,hC,h₁,h₂⟩


theorem StageLimit.one_loop {f : ℕ → Stage e.selection 1} (h : StageLimit f g S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StageLimit (f ∘ φ) g S ∧
      ∃ F D G b C, StageMap (f ∘ φ) F D G ∧ BoundaryLoop D b ∧
        LogMotion (fun n => (f (φ n)).escapingSet) b C ∧
        ((f (φ 0)).direction = 1 → EndCharts F D) ∧
        ((f (φ 0)).direction = -1 → EndCharts (mirror F) (flip D)) := by
  obtain ⟨ψ,_,_,hp,hc,hu⟩ := h.upper
  obtain ⟨c,_,φ,hφ,ht⟩ := Stage.extract_offset hc.large
  have hh := hc.along hφ.tendsto_atTop
  obtain ⟨_,_,_,_,hs,hb,hl,he,hf⟩ :=
    (hu.along hφ.tendsto_atTop).lower_loop hh (c := c) ht
  exact ⟨ψ ∘ φ,hp.comp hφ,hh,_,_,_,_,_,hs,hb,hl,he,hf⟩

end LeanLibrary.EscapePaths
