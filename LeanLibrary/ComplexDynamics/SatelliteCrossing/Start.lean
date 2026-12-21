module

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Scale
public import LeanLibrary.ComplexDynamics.StripCuts.Result

/-! SatelliteCrossing — Start. -/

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

/-- The factor 1/q₁ comes from the primary parameter map, even though
the separating trace lives on the last chart of the word. -/
theorem Supply.size_bound (g : Supply n) : Size n := by
  obtain ⟨R,hR,C,hC,Q,hh⟩ := g
  obtain ⟨K,hK,hs⟩ := rotation
  obtain ⟨A,hA,h⟩ := hs hR
  obtain ⟨B,hB,hb⟩ := all_levels
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hk : 0 < K := zero_lt_one.trans hK
  refine ⟨max Q (A*C), B*(K*C*2^(n+1)),by positivity,?_⟩
  intro ang mH roots hg ht hq E
  have hu := hh hg ht (fun i hi => (le_max_left _ _).trans_lt (hq i hi))
  have hr := h hC hg ht ((le_max_right _ _).trans_lt (hq n le_rfl)) hu
  have hw := (E n).data.wake
  obtain ⟨y,hy⟩ := reaches (roots n) (turn_external hw (vertex_closed hw))
  obtain ⟨D,hD,_⟩ := unique_satellite hg n hy
  refine (diam_mono (capture hg E (le_refl n)) (closed_wake_continuum hw).1.isBounded).trans
    ((hb hg E n y hy D hD).trans ?_)
  rw [Complex.norm_ratCast,signed_angle (ht 0 (Nat.zero_le n))]
  exact (mul_le_mul_of_nonneg_left (hr _ hy _ hD) (by positivity)).trans_eq
    (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

theorem Supply.start (g : Supply n) (hn : 0 < n) : Start n :=
  of_size hn g.size_bound

/-- This form asks for paths on the last rotation chart. The
radius and constant may be chosen separately for every fixed n. -/
theorem from_arcs (hR : 0 < R) (hC : 1 ≤ C) (Q : ℝ)
    (h : ∀ {ang mH roots}, FromMain ang (mH,roots) → Signed ang n → High Q ang n →
      ∃ P, Node (chainPeriod ang n) (mH n) R P ∧ Bounds P R (chainPeriod ang n) n ∧
        ∃ γ, Arc P (digitOf (ang n)) C γ) : Supply n := by
  refine ⟨R,hR,C,hC,Q,?_⟩
  intro ang mH roots hg ht hq
  obtain ⟨P,hP,hb,γ,ha⟩ := h hg ht hq
  have hm : 2 ≤ |(digitOf (ang n):ℝ)| := by
    rw [absolute_digit (ht n le_rfl)]
    exact_mod_cast (show 2 ≤ (ang n).den from hg.2.large n)
  exact ⟨P,hP,hb,ha.cross hm⟩

end LeanLibrary.SatelliteCrossing
