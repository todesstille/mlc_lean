module

public import LeanLibrary.ComplexDynamics.EscapePaths.SignedCone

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


def Calibration.rise (e : Calibration) := max (ConicalTravel.threshold e.profile) 0

theorem Calibration.rise_nonneg (e : Calibration) : 0 ≤ e.rise := le_max_right _ _

theorem SignedCone.raise (h : SignedCone F a U X R H₀) (hL : H₀ ≤ L) :
    SignedCone F a U X R L := by
  have hc : cone L ⊆ cone H₀ := fun z hz => lt_of_le_of_lt (add_le_add_left hL _) hz
  have he : LocalShift.entry L ⊆ LocalShift.entry H₀ :=
    fun z hz => ⟨hz.1,hz.2.1,hL.trans_lt hz.2.2⟩
  exact ⟨h.input,h.width,h.regular,h.lifts,h.hol.mono hc,fun _ hz => h.nz _ (hc hz),
    h.match_on.mono he,fun z hz k hw => h.shift z (hc hz) k (he hw)⟩

theorem Calibration.has_cone (e : Calibration) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) e.scale) (hs : LiftSeam.sector a) (hi : SheetVertex.Sign s) :
    ∃ X, SignedCone F a (surface e.strip F S a s) X (|a⁻¹.re|-e.loss+1) e.rise := by
  by_cases hp : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re]; exact div_nonneg hp.le (normSq_nonneg _)
    rw [surface,ite_eq_left hp,abs_of_nonneg hh]
    have h := ConicalChart.calibrated e.valid hb ha hs.1
      (by simpa [abs_of_pos hp] using hs.2) hi le_rfl
    exact ⟨_,(signed_cone_of_room h hb).raise (le_max_left _ _)⟩
  have hh : a⁻¹.re ≤ 0 := by
    rw [inv_re]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (normSq_nonneg _)
  rw [surface,ite_eq_right hp,abs_of_nonpos hh,← mirror_reciprocal]
  have h := ConicalChart.calibrated e.valid (mirror_based hb) (a := angleMirror a)
    (by simpa [angleMirror] using ha) (by simpa [angleMirror] using hs.1)
    (by simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hs.2) hi le_rfl
  exact ⟨_,(signed_cone_of_room h (mirror_based hb)).reflect.raise (le_max_left _ _)⟩

structure Slanted (e : Calibration) (ρ L : ℝ) : Prop where
  pos : 0 < ρ
  narrow : ρ ≤ 1/32
  bound : UniformChildSlope.Bound e.strip e.loss e.scale L ρ

theorem slanted_exists (hr : 0 < ρ) (hs : ρ ≤ 1/32) : ∃ e L, Slanted e ρ L := by
  obtain ⟨L,hL⟩ := UniformChildSlope.operators hr hs
  obtain ⟨C,_,hc⟩ := hL _ NormalizedTransit.allowance_pos le_rfl
  obtain ⟨n,hn⟩ := hc.exists
  obtain ⟨δ,hd,d,T,R,Y,he,ht⟩ := hn 3
  exact ⟨⟨d,T,R,Y,n,_,C,δ,hd,he⟩,L,hr,hs,ht⟩

end LeanLibrary.EscapePaths
