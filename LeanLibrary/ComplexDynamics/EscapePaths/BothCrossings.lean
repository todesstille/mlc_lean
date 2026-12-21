module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseActual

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

variable {B₃ : ℕ → ℂ → ℂ}

variable {kSeq : ℕ → ℕ} {ζ : ℕ → ℂ}


theorem StagePaths.negative_crossing (h : StagePaths f₀ F D G b C)
    (hs : StageLimit f₀ g S) (hn : (f₀ 0).direction = -1) :
    ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f₀ n).phase B := by
  obtain ⟨q,hi,hq⟩ := hs.arc h.sheet h.disks h.family h.matching
  have hg := mirror_based hs.based
  have hp := h.boundary.reflected
  have hm := h.motion.reflected
  have hx : Perturbation (mirror F) (flip D) (normalizedCoeff (mirror g)) (reverseFamily G)
      (reverseSet (fun n => (f₀ n).escapingSet)) (reverseClock b) (projectMotion (reverseLog C)) := by
    refine ⟨h.family.reflected,h.reads.reflected,hm.motion,hm.meets,PassageLifts.tracks (h.lifts.2 hn) hm hp,?_⟩
    intro a ha
    obtain ⟨e⟩ := calibration_exists
    have hu : turn a = 1 := by
      rcases ha with rfl|rfl
      · exact turn_one_iff.mpr ⟨-1,by norm_num⟩
      exact turn_one_iff.mpr ⟨1,by norm_num⟩
    obtain ⟨U,hu,hv,hr⟩ := hs.neg_passages h.sheet h.disks h.family h.matching hu e
    have hh := hs.full_read h.sheet h.disks h.family h.matching h.isolated h.reads
    exact ⟨U,_,hu,hv,hr,hh.reflected.deep a⟩
  have he : mirror F =ᶠ[𝓝 0] normalizeValue (mirror g) := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 27/8)] with z hz
    exact (hs.neg_disk h.sheet h.disks h.family h.matching).2 hz
  have hd := (normalized_drift hg).congr he.symm
  have h₀ : deriv (mirror F) 0 ≠ 0 := by rw [he.deriv_eq,normalized_unit hg];exact one_ne_zero
  have hw : Turns (mirror F) (flip D) (reverseClock b) := EndCharts.wind (h.negative hn) h.sheet.reflected h.disks.reflected (connected_flip h.connected) hp
  obtain ⟨M,hM,hh⟩ := hx.crossing h.sheet.reflected h.disks.reflected (connected_flip h.connected)
    hd h₀ (h.negative hn) hi.reflected ((starRingEnd ℂ).injective.comp hq) hp hw
    (Stage.physical hs.large).reflected
  exact ⟨M,hM,hh.mono fun _ hv => Crossing.unmirror hv⟩

theorem StagePaths.crossing (h : StagePaths f₀ F D G b C) (hs : StageLimit f₀ g S) :
    ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f₀ n).phase B := by
  rcases (f₀ 0).sign_direction with hn|hn
  · exact hs.connected_crossing h.sheet h.disks h.connected (h.positive hn) h.boundary
      h.family h.matching h.isolated h.reads h.motion.motion h.motion.meets
      (PassageLifts.tracks (h.lifts.1 hn) h.motion h.boundary)
  exact h.negative_crossing hs hn

/-- All signed words of any prescribed positive height. There is no
upper bound on the height and no balance condition between digits. -/
theorem supply (d : ℕ) (hd : 0 < d) : Supply d := by
  obtain ⟨e,ρ,L,hc⟩ := height_exists d
  apply supply_of_stages e.selection hd
  intro f g S hs
  obtain ⟨φ,hφ,F,D,G,b,C,h⟩ := hs.paths hd hc
  exact ⟨φ,hφ,h.crossing (hs.along hφ.tendsto_atTop)⟩

end LeanLibrary.EscapePaths
