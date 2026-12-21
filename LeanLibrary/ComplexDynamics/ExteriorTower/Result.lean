module

public import LeanLibrary.ComplexDynamics.ExteriorTower.Detection

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Result

/-! ExteriorTower — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorTower

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

open LeanLibrary.LocalExteriorLift
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition
open LeanLibrary.PhysicalDiskTower LeanLibrary.HyperbolicComponents
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteCrossing
variable {W : List (ℂ × ℤ)} {T : List ℤ} {ang : ℕ → ℚ} {mH : ℕ → Set ℂ}
variable {roots : ℕ → ℂ} {words : ℕ → List ℤ} {Q : ℂ → ℂ} {i j : ℕ}
open LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency LeanLibrary.CardioidPortrait
open LeanLibrary.FixedCopyStart

/-- Only orbit relations on the finite strip are needed. Both
representatives and both finite times may vary along the path. -/
def Arms (F : ℂ → ℂ → ℂ) (Ω D : ℂ → Set ℂ) (r : ℝ) (m : ℤ) (B : ℝ) :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc (-1) 1) ∧ γ (-1) = ((m:ℂ)+1)⁻¹ ∧
    γ 1 = ((m:ℂ)-1)⁻¹ ∧ ∀ t ∈ Ioo (-1) 1,
      (γ t).im < 0 ∧ ‖(m:ℂ)-(γ t)⁻¹‖ ≤ B ∧ hit F Ω D r (γ t)

theorem arc (h : Generated R Y r K W F Ω α D)
    (b : Settings d L R Y l μ C δ r K) (hm : B+1/targetR r < |(m:ℝ)|)
    (ha : Arms F Ω D r m B) :
    ∃ γ, Arc (gamma F r α) m B γ := by
  obtain ⟨γ,hc,hl,hr,he⟩ := ha
  refine ⟨γ,hc,hl,hr,fun t ht => (he t ht).1,fun t ht => (he t ht).2.1,?_⟩
  intro t ht
  obtain ⟨_,hb,hx⟩ := he t ht
  refine exterior h b ?_ hx
  rw [mem_ball_zero_iff]
  have hr' := target_pos b.radius.pos
  have hp := norm_sub_norm_le (m:ℂ) (γ t)⁻¹
  rw [norm_intCast,norm_inv] at hp
  have hu : (targetR r)⁻¹ < ‖γ t‖⁻¹ := by rw [← one_div];linarith
  by_contra! hle
  exact hu.not_ge (by simpa only [one_div] using one_div_le_one_div_of_le hr' hle)

def units (ang : ℕ → ℚ) (i : ℕ) := [digitOf (ang i)]

/-- A fixed-height analytic input with only the final dynamical family,
its signed construction and the last denominator as data. -/
theorem supply (b : Settings d L R Y l μ C δ r K) (hn : 0 < n)
    (hB : 1 ≤ B) (T : ℝ)
    (ha : ∀ {ang : ℕ → ℚ}, Signed ang n → High T ang n →
      ∀ {F Ω α D}, Generated R Y r K (history (units ang) n) F Ω α D →
        Arms F Ω D r (digitOf (ang n)) B) : Supply n := by
  refine from_arcs (target_pos b.radius.pos) hB (max T (max K (B+1/targetR r))) ?_
  intro ang mH roots hg ht hq
  have hw : Blocks K ang (units ang) n :=
    signed_blocks ang (fun _ hi => ht _ hi.le)
      (fun i hi => lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) (hq i hi.le))
  obtain ⟨U,hu,hp⟩ := tower b hg hw
  have hx := hp n le_rfl
  rw [Presented,ite_eq_right hn.ne'] at hx
  obtain ⟨F,Ω,α,D,h,he⟩ := hx
  have hc := hu.charts n le_rfl
  refine ⟨U n,hc.node,hc.bounds,?_⟩
  rw [he]
  have hm := absolute_digit (ht n le_rfl)
  apply arc h b
  · rw [hm]
    exact ((le_max_right ..).trans (le_max_right ..)).trans_lt (hq n le_rfl)
  exact ha ht (fun i hi => (le_max_left ..).trans_lt (hq i hi)) h

end LeanLibrary.ExteriorTower
