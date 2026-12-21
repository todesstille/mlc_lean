module

public import LeanLibrary.ComplexDynamics.TranslatedBands.Result

/-! Confinement by continua joining excluded regions of a closed wake. -/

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

theorem compact_join (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem disk_lower (hz : z ∈ diskAt j ρ) : z.im < 0 := by
  have he := (im_le_norm _).trans_lt (show ‖z-((j:ℂ)-ρ*I)‖ < ρ from
    by rw [← dist_eq_norm];exact hz)
  simp at he
  linarith

theorem join_disk (hp : 0 < ρ) (hx : x ∈ diskAt j ρ) :
    segment ℝ (j:ℂ) x ⊆ insert (j:ℂ) (diskAt j ρ) := by
  have h₀ : (j:ℂ) ∈ closure (diskAt j ρ) := by
    rw [diskAt,closure_ball _ hp.ne',mem_closedBall,dist_eq_norm,sub_sub_cancel,
      norm_mul,norm_I,mul_one,Complex.norm_of_nonneg hp.le]
  have h₁ : x ∈ interior (diskAt j ρ) := by rwa [show interior (diskAt j ρ) = _ from isOpen_ball.interior_eq]
  have hh : Convex ℝ (diskAt j ρ) := convex_ball _ _
  rw [segment_subset_iff]
  intro a b ha hb he
  rcases ha.eq_or_lt with rfl|ha
  · rw [zero_add] at he
    rw [he,zero_smul,one_smul,zero_add];exact Or.inr hx
  rcases hb.eq_or_lt with rfl|hb
  · rw [add_zero] at he
    rw [he,one_smul,zero_smul,add_zero];exact Or.inl rfl
  exact Or.inr (interior_subset (hh.openSegment_closure_interior_subset_interior h₀ h₁
    ⟨_,_,ha,hb,he,rfl⟩))

/-- The connecting continuum only has to meet a tangent disk, stay
below the real line off X, and reach a point below the strip. -/
def Link (X : Set ℂ) (t B ρ : ℝ) (j : ℤ) :=
  ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ S ⊆ closedBall 0 t ∧
    (∀ z ∈ S, z.im < 0 ∧ z ∉ X) ∧ (S ∩ diskAt j ρ).Nonempty ∧ ∃ y ∈ S, y.im < -B

theorem add_top (hp : 0 < ρ) (hj : |(j:ℝ)| ≤ t) (hd : Disjoint (diskAt j ρ) X)
    (h : Link X t B₀ ρ j) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ S ⊆ closedBall 0 t ∧
      (∀ z ∈ S, z = (j:ℂ) ∨ z.im < 0 ∧ z ∉ X) ∧ (j:ℂ) ∈ S ∧ ∃ y ∈ S, y.im < -B₀ := by
  obtain ⟨S,hc,hs,hb,hh,⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  have hu : (j:ℂ) ∈ closedBall (0:ℂ) t := by rw [mem_closedBall_zero_iff,norm_intCast];exact hj
  refine ⟨S ∪ segment ℝ (j:ℂ) x,hc.union (compact_join _ _),
    IsPreconnected.union x hx (right_mem_segment ..) hs (convex_segment ..).isPreconnected,
    union_subset hb ((convex_closedBall _ _).segment_subset hu (hb hx)),?_,
    Or.inr (left_mem_segment ..),y,Or.inl hy,hy'⟩
  intro z hz
  rcases hz with hz|hz
  · exact Or.inr (hh z hz)
  rcases join_disk hp hx' hz with he|he
  · exact Or.inl he
  exact Or.inr ⟨disk_lower he,Set.disjoint_left.mp hd he⟩

end LeanLibrary.StripCuts
