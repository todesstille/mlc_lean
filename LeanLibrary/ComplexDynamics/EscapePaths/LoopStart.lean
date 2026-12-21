module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopTrack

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


structure EntryLift (G Yₙ : ℕ → ℂ × ℂ → ℂ) (X : ℂ → ℂ) (m₁ : ℤ) (R : ℝ) : Prop where
  read : ∀ z ∈ far R, ∀ a : ℂ, InverseAt G Yₙ 1 a z (X (z+m₁))

theorem EntryLift.start (h : EntryLift G Yₙ X m₁ R) (hc : LogMotion E b C)
    (hz : b 0 + a + l₀ ∈ far R) :
    Tendsto (uncurry (fun n => onStrip Yₙ C l₀ n 0)) (nearby a)
      (𝓝 (slice X (b 0) (l₀+m₁) a)) ∧
    ∀ᶠ p in nearby a, G p.1 (p.2,onStrip Yₙ C l₀ p.1 0 p.2) =
      projectMotion C p.1 0 p.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ => (p.1,p.2,entryTime C l₀ p.1 0 p.2))
      (nearby a) (atTop ×ˢ 𝓝 (a,b 0 + a + l₀)) := by
    simp only [entryTime_zero]
    exact tendsto_fst.prodMk (tendsto_snd.prodMk_nhds
      ((((hc.near a).point 0).add tendsto_snd).add_const (l₀:ℂ)))
  have hh := h.read _ hz a
  refine ⟨?_,?_⟩
  · rw [slice,Int.cast_add,show b 0 + ((l₀:ℂ)+m₁) + a = b 0 + a + l₀ + m₁ by ring]
    exact hh.1.lim.comp ht
  filter_upwards [ht.eventually hh.2] with p hp
  have he : turn p.2 * target (1 * entryTime C l₀ p.1 0 p.2) = projectMotion C p.1 0 p.2 := by
    have hu : tick 0 = 0 := by apply Subtype.ext; simp [tick_coe]
    rw [one_mul,entryTime_target,hu]
    rfl
  exact hp.trans he

theorem Margins.start (h : Margins C B₁ i l₀ L δ K)
    (hc : LogMotion E b C) (ht : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (ha : a ∈ K) (hr : R < L) :
    b 0 + a + l₀ ∈ far R := by
  have hl := (h.limit hc (ht a) ha 0).1
  simp only [loopClock_zero,add_zero] at hl
  exact hr.trans_le hl

theorem Margins.grow (h : Margins C B₁ i l₀ L δ K) (hl : R ≤ L) :
    Margins C B₁ i l₀ R δ K := by
  intro a ha
  filter_upwards [h a ha] with p hp x
  exact ⟨by linarith [(hp x).1],by linarith [(hp x).2]⟩

theorem EntryLift.transient (h : RightInverse F D Y X v τ) (hb : BoundaryLoop D b)
    (x : ℝ) (hz : loopClock b x + (l₀:ℂ) + m₁ ∈ far τ) :
    X (loopClock b x + (l₀:ℂ) + m₁) ∈ transient F D := by
  refine ⟨1,?_⟩
  rw [iterate_one,h.right _ hz,target_shift,target_shift,loopClock_floor,target_shift]
  exact hb.outside _

end LeanLibrary.EscapePaths
