module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseTrace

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


local notation "east" => Filter.comap Complex.re atTop

theorem RightInverse.same_tip (h : RightInverse F D A X v τ)
    (hh : RightInverse F D A Y w R) : v = w := by
  have ht := east_add 0
  refine tendsto_nhds_unique ?_ (hh.limit.comp ht)
  exact (h.limit.comp ht).congr' ((ht.eventually (east_gt (max τ R))).mono fun _ hz => h.unique hh hz)

theorem RightInverse.align (h : RightInverse F D A X v τ)
    (hh : RightInverse F D A (fun z => Y (z-m₁)) w r)
    (hi : ∀ z ∈ far R, ∀ a, InverseAt G Yₙ 1 a z (Y z)) :
    v = w ∧ ∃ M, EntryLift G Yₙ X m₁ M := by
  refine ⟨h.same_tip hh,max R (max τ r-m₁),⟨?_⟩⟩
  intro z hz a
  obtain ⟨hl,hu⟩ := max_lt_iff.mp (show max R (max τ r-m₁) < z.re from hz)
  have he := h.unique hh (show z+m₁ ∈ far (max τ r) from by
    change max τ r < (z+m₁).re
    rw [add_re,intCast_re]; linarith)
  rw [add_sub_cancel_right] at he
  rw [he]
  exact hi _ hl a

theorem Origin.flight_eq (f : Origin o) (t : ℂ) :
    f.flight t = ((f.child.ang 0).den:ℂ) + f.direction*t := by
  rw [Origin.flight,f.recip,f.digit_eq]
  linear_combination ((f.child.ang 0).den:ℂ) * f.sq

theorem OriginLimit.clock_pos (h : OriginLimit f₄ g S) (hs : (f₄ 0).direction = 1) :
    FlightClock (fun n => ((f₄ n).child.ang 0).den)
      (fun n => (f₄ n).flight) (fun _ _ => 0) := by
  intro a
  exact Eventually.of_forall fun p => by simp [Origin.flight_eq,h.orientation,hs]

theorem OriginLimit.clock_neg (h : OriginLimit f₄ g S) (hs : (f₄ 0).direction = -1) :
    FlightClock (fun n => ((f₄ n).child.ang 0).den)
      (fun n => glass (f₄ n).flight) (fun _ _ => 0) := by
  intro a
  exact Eventually.of_forall fun p => by simp [glass,Origin.flight_eq,h.orientation,hs,angleMirror]

end LeanLibrary.EscapePaths
