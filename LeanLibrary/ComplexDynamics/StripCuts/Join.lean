module

public import LeanLibrary.ComplexDynamics.StripCuts.Link

/-! StripCuts — Join. -/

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

theorem finish (hB : 0 < B₀) (hp : 0 < ρ)
    (hb : ∀ z ∈ closedBall (0:ℂ) t, z ∈ X → -B₀ ≤ z.im)
    (hi : |(i:ℝ)| ≤ t) (hj : |(j:ℝ)| ≤ t)
    (h₁ : i < 0) (h₂ : 0 < j) (hw : Valid W)
    (hd : Disjoint (diskAt i ρ) X) (hd' : Disjoint (diskAt j ρ) X)
    (hl : Link X t B₀ ρ i) (hr : Link X t B₀ ρ j) :
    ∃ S : Set ℂ, Barrier S (offset W) i j ∧ S ⊆ closedBall 0 t ∧
      ∀ z ∈ S, z.im < 0 → z ∉ X := by
  obtain ⟨U,hu,hp₁,hb₁,hc₁,hi',x,hx,hx'⟩ := add_top hp hi hd hl
  obtain ⟨V,hv,hp₂,hb₂,hc₂,hj',y,hy,hy'⟩ := add_top hp hj hd' hr
  let S := (U ∪ segment ℝ x y) ∪ V
  have ha : IsPreconnected S :=
    IsPreconnected.union y (Or.inr (right_mem_segment ..)) hy
      (IsPreconnected.union x hx (left_mem_segment ..) hp₁ (convex_segment ..).isPreconnected) hp₂
  have hs : S ⊆ closedBall 0 t :=
    union_subset (union_subset hb₁ ((convex_closedBall _ _).segment_subset (hb₁ hx) (hb₂ hy))) hb₂
  have hm : Convex ℝ {z : ℂ | z.im < -B₀} := convex_halfSpace_lt imLm.isLinear _
  have hh (z) (hz : z ∈ S) : z = i ∨ z = j ∨ z.im < 0 ∧ z ∉ X := by
    rcases hz with (hz|hz)|hz
    · exact (hc₁ z hz).imp_right Or.inr
    · have h' : z.im < -B₀ := hm.segment_subset hx' hy' hz
      exact Or.inr (Or.inr ⟨by linarith,h'.not_ge ∘ hb z (hs (Or.inl (Or.inr hz)))⟩)
    exact Or.inr (hc₂ z hz)
  have he : |(offset W).re| < 1 :=
    (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp (center_inside hw))
  have hl' : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
  have hr' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hi₀ : (offset W).im = 0 := by simp [offset]
  refine ⟨S,⟨(hu.union (compact_join _ _)).union hv,ha,Or.inl (Or.inl hi'),Or.inr hj',
    by simp [hi₀],by simp [hi₀],by rw [intCast_re];exact hl'.trans_lt (abs_lt.mp he).1,
    by rw [intCast_re];exact (abs_lt.mp he).2.trans_le hr',?_,?_⟩,hs,?_⟩
  · intro z hz
    rcases hh z hz with rfl|rfl|hs'
    · simp [hi₀]
    · simp [hi₀]
    exact hs'.1.le.trans_eq hi₀.symm
  · intro hz
    rcases hh _ hz with h|h|h
    · exact integer_ne hw h₁.ne h.symm
    · exact integer_ne hw h₂.ne' h.symm
    exact h.1.ne hi₀
  intro z hz hl
  rcases hh z hz with rfl|rfl|h
  · simp at hl
  · simp at hl
  exact h.2

end LeanLibrary.StripCuts
