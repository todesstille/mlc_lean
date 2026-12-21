module

public import LeanLibrary.ComplexDynamics.EscapePaths.GermOverlap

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


theorem read_zero (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ) (s c : ℂ) :
    readMap F D Y U L s c 0 = 0 := by
  apply dite_eq_right
  rintro ⟨_,h⟩
  exact h.ne.1 rfl

def filledDomain (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (s c : ℂ) := insert (0:ℂ) (readDomain F D Y U L s c)

theorem ReadingMotion.filled (h : ReadingMotion f₂ G F D Y U c)
    (hc : StageLimit f₂ g S) (hf : Fitting f₂ G) :
    let V := filledDomain F D Y U (-e.loss) (f₂ 0).direction c
    let H := readMap F D Y U (-e.loss) (f₂ 0).direction c
    Family H V (extended f₂ G) ∧ Matches f₂ (extended f₂ G) ∧
      Reads H V (extended f₂ G) (fun n => (f₂ n).escapingSet) := by
  have hh (a : ℂ) : Flow (a,0) (extended f₂ G) (turn a * readMap F D Y U
      (-e.loss) (f₂ 0).direction c 0) := by
    have hz := mem_ball_self (x := (0:ℂ)) (by norm_num : (0:ℝ) < 27/8)
    rw [read_zero,← show turn a * normalizeValue g 0 = turn a * 0 by rw [norm_value_zero hc.based]]
    exact (show Flow (a,0) (fun n => (f₂ n).localAction) (turn a * normalizeValue g 0)
      from ⟨hc.family.analytic _ _ hz,hc.family.limit _ _ hz⟩).congr
        ((hc.central hf a).mono fun _ he => he.symm)
  refine ⟨⟨?_,?_⟩,hc.central hf 0,?_⟩
  · intro a v hv
    rcases hv with rfl|hv
    · exact (hh a).hol
    exact h.maps.1.analytic a v hv
  · intro a v hv
    rcases hv with rfl|hv
    · exact (hh a).lim
    exact h.maps.1.limit a v hv
  intro a v hv hn
  exact h.maps.2 a v ((mem_insert_iff.mp hv).resolve_left hn) hn

end LeanLibrary.EscapePaths
