module

public import LeanLibrary.ComplexDynamics.StripCuts.Trapping

/-! StripCuts — Push. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StripCuts

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude LeanLibrary.TranslatedBands

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ} {i j : ℤ} {X Y : Set ℂ} {B₀ ρ t : ℝ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

def Passage (X : Set ℂ) (t B ρ : ℝ) :=
  ∃ i j : ℤ, i < 0 ∧ 0 < j ∧ |(i:ℝ)| ≤ t ∧ |(j:ℝ)| ≤ t ∧
    Link X t B ρ i ∧ Link X t B ρ j

theorem pushed (hB : 0 < B₀) (hp : 0 < ρ) (ht : 1 ≤ t)
    (hl : Valid L) (hw : Valid W) (hm : 4*t+4 ≤ |(m:ℝ)|)
    (he : ∀ z, ‖z‖ ≤ t → param (P (window L m z)) ∈ X → -B₀ ≤ z.im)
    (hd : ∀ j : ℤ, |(j:ℝ)| ≤ t → j ≠ 0 →
      Disjoint (diskAt j ρ) ((param ∘ P ∘ window L m) ⁻¹' X))
    (ha : Passage ((param ∘ P ∘ window L m) ⁻¹' X) t B₀ ρ) :
    Cuts X P (offset (L ++ m::W))
      (5*t*(size W:ℝ)^2 / (size (L ++ m::W):ℝ)^2) := by
  obtain ⟨i,j,h₁,h₂,hi,hj,hs,hv⟩ := ha
  obtain ⟨S,hc,hσ,hx⟩ := finish hB hp (fun z hz => he z (mem_closedBall_zero_iff.mp hz))
    hi hj h₁ h₂ hw (hd i hi h₁.ne) (hd j hj h₂.ne') hs hv
  obtain ⟨b,h⟩ := frame hl m
  have hb (z) (hz : z ∈ S) := mem_closedBall_zero_iff.mp (hσ hz)
  refine ⟨_,_,_,h.transport ht hm hw hc hb,?_,?_⟩
  · exact image_subset_iff.mpr (fun z hz => h.radius ht hm hw (hb z hz))
  rintro _ ⟨z,hz,rfl⟩ hi
  rw [show (offset (L ++ m :: W)).im = 0 by simp [offset],h.below (far ht hm (hb z hz))] at hi
  exact hx z hz hi

theorem fit (hδ : 0 < δ) (hk : 2 ≤ K) (hk' : 1+1/(δ/2) ≤ K) (hl : LargeList K L)
    (hw : Valid W) (hm : K < |(m:ℝ)|) : offset (L ++ m::W) ∈ ball (0:ℂ) (δ/2) := by
  cases L with
  | nil =>
    have h₁ : 1/(δ/2) < ‖(m:ℂ)-offset W‖ := by
      have hh := norm_sub_norm_le (m:ℂ) (offset W)
      rw [norm_intCast] at hh
      have hu : ‖offset W‖ < 1 := mem_ball_zero_iff.mp (center_inside hw)
      linarith
    rw [one_div] at h₁
    rw [List.nil_append,mem_ball_zero_iff,offset,ratio,Rat.cast_inv,Rat.cast_sub,
      Rat.cast_intCast,norm_inv]
    exact (inv_lt_comm₀ (lt_trans (by positivity) h₁) (half_pos hδ)).mpr h₁
  | cons a L =>
    rw [← at_tail,BlockWindow.window,comp_apply]
    apply fraction_range hk (half_pos hδ) hk' hl
    have hu := gap (hk.trans hm.le) (center_inside hw)
    rw [mem_ball_zero_iff,fraction,norm_inv]
    exact inv_lt_one_of_one_lt₀ hu

end LeanLibrary.StripCuts
