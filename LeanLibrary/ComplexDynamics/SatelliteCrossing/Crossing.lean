module

public import LeanLibrary.ComplexDynamics.PreprintInputs.Result
public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! From a bounded reciprocal crossing to the fixed-height input for both papers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteCrossing

open Complex Function Set Filter Metric Topology
open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BlockFraction
open LeanLibrary.HighTypeLimb LeanLibrary.RotationSheets LeanLibrary.RotationTree
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteNesting LeanLibrary.PhysicalDiskTower
open LeanLibrary.FixedCopyStart LeanLibrary.PrimaryCascade LeanLibrary.LimbParameterTransfer
variable {ang : ℕ → ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ}
variable {n d : ℕ} {m : ℤ} {θ : ℚ} {R C K r B : ℝ} {a b z : ℂ}
variable {P F : ℂ → ℂ} {γ : ℝ → ℂ} {S : Set ℂ}
open LeanLibrary.FiniteLimbScale LeanLibrary.LimbSheets LeanLibrary.ClosedWake
open LeanLibrary.TowerBarrier LeanLibrary.MarkedWake LeanLibrary.BottomCut

/-- A trace can be produced one piece at a time. Only its open part
needs a certificate of escape. All the endpoints can lie on M. -/
theorem crossing_of_trace (hc : IsPreconnected S)
    (hl : (-1 : ℂ) ∈ closure S) (hr : (1 : ℂ) ∈ closure S)
    (hb : ∀ z ∈ S, ‖z‖ ≤ C)
    (ht : ∀ z ∈ S, z.im < 0 ∧ F z ∉ baseSet)
    (he : ∀ z ∈ closure S, z ∈ S ∨ z = -1 ∨ z = 1) :
    Crossing F C := by
  have hh : closure S ⊆ closedBall (0:ℂ) C :=
    closure_minimal (fun z hz => mem_closedBall_zero_iff.mpr (hb _ hz)) isClosed_closedBall
  have hx (z) (hz : z ∈ closure S) : z.im < 0 ∨ z = -1 ∨ z = 1 :=
    (he _ hz).imp (fun h => (ht _ h).1) id
  refine ⟨closure S,-1,1,⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hh,
    hc.closure,hl,hr,by simp,by simp,by simp,by simp,?_,?_⟩,
    by simp,by simp,?_,fun _ hz => mem_closedBall_zero_iff.mp (hh hz),?_⟩
  · intro z hz
    rcases hx z hz with h|rfl|rfl
    · exact h.le
    · simp
    · simp
  · intro h
    simpa using hx 0 h
  · intro z hz hi
    rcases hx z hz with h|rfl|rfl
    · exact (h.ne hi).elim
    · simp
    · simp
  intro z hz hi
  rcases he _ hz with h|rfl|rfl
  · exact (ht _ h).2
  · simp at hi
  · simp at hi

theorem crossing_of_path (hp : ContinuousOn γ (Icc (-1) 1)) (hl : γ (-1) = -1)
    (hr : γ 1 = 1) (hb : ∀ t ∈ Ioo (-1) 1, ‖γ t‖ ≤ C)
    (ht : ∀ t ∈ Ioo (-1) 1, (γ t).im < 0 ∧ F (γ t) ∉ baseSet) :
    Crossing F C := by
  let S := γ '' Ioo (-1) 1
  have h : closure S = γ '' Icc (-1) 1 := by
    refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hp).isClosed) ?_
    have he : closure (Ioo (-1:ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
    rw [← he]
    exact ContinuousOn.image_closure (by rw [he];exact hp)
  apply crossing_of_trace (S := S) (isPreconnected_Ioo.image γ (hp.mono Ioo_subset_Icc_self))
  · rw [h];exact ⟨-1,by norm_num,hl⟩
  · rw [h];exact ⟨1,by norm_num,hr⟩
  · rintro _ ⟨t,ht',rfl⟩;exact hb t ht'
  · rintro _ ⟨t,ht',rfl⟩;exact ht t ht'
  rw [h]
  rintro _ ⟨t,⟨ha,hb'⟩,rfl⟩
  rcases ha.eq_or_lt with rfl|ha
  · exact Or.inr (Or.inl hl)
  rcases hb'.eq_or_lt with rfl|hb'
  · exact Or.inr (Or.inr hr)
  exact Or.inl ⟨_,⟨ha,hb'⟩,rfl⟩

end LeanLibrary.SatelliteCrossing
