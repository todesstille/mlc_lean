module

public import LeanLibrary.ComplexDynamics.StraightenedOrbits.Charts

/-! StraightenedOrbits — Matching. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StraightenedOrbits

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks



open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ}

open LeanLibrary.SatellitePlanes

open LeanLibrary.DynamicalRays LeanLibrary.Surgery LeanLibrary.CanonicalRays
open LeanLibrary.MarkedStraightening
variable {P A : Plane} {c e : ℂ} {Φ Ψ : ℂ ≃ₜ ℂ}
open LeanLibrary.RationalLanding LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn

theorem Chart.matching (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ j) (hj : j ≤ n) :
    tip P i j c ∈ small P i b c ∧ Φ (tip P i j c) = tip P b j e := by
  let S := (P.drop i).sectors
  let T : ShiftSectors S (b-i-1) := (tower_exists (shifted_chain (P.drop i).main.2 S _)).some
  have ha := match_shift (P.drop i).main.2 S _ (P.shift hi)
  have he : b-i-1+(j-b)+1 = j-i := by omega
  have hL : c ∈ levelLocus S (b-i-1+(j-b)+1) := by
    rw [he]
    exact level_nesting (P.drop i).main.2 S (Nat.sub_le_sub_right hj i) hc
  obtain ⟨_,ht,hm,hm',_⟩ :=
    marked_shift (P.drop i).main.2 T hL ((chart_iff hi).mp h)
  have ht' : e ∈ levelLocus (P.drop b).sectors (j-b) :=
    level_nesting (P.drop b).main.2 _ (Nat.sub_le_sub_right hj b)
      (h.parameter hc hi (hb.trans hj)).2.2
  have hz := same_tip ht' ht (congrFun ha.2 (j-b))
  rw [he] at hm hm'
  exact ⟨hm,hm'.trans hz.symm⟩

theorem Chart.orbit (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ j) (hj : j ≤ n) (l : ℕ) :
    (quadraticMap c)^[period P i b*l] (tip P i j c) ∈ small P i b c ∧
    Φ ((quadraticMap c)^[period P i b*l] (tip P i j c)) =
      (quadraticMap e)^[l] (tip P b j e) := by
  obtain ⟨hm,he⟩ := h.matching hc hi hb hj
  have hw := invariant hc hi (hb.trans hj)
  obtain ⟨_,_,hd,he'⟩ := conjugate_power (Realizes.topological h)
    ((differentiable_quadraticMap c).iterate _).continuous hw l
  rw [iterate_mul,he' _ (hd hm),he]
  exact ⟨hw.iterate l hm,rfl⟩

theorem Chart.germ (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ j) (hj : j ≤ n) :
    ∀ᶠ z in 𝓝 (tip P i j c), Φ ((quadraticMap c)^[period P i j] z) =
      (quadraticMap e)^[period P b j] (Φ z) := by
  obtain ⟨U,hu,hk,he⟩ := conjugate_power (Realizes.topological h)
    ((differentiable_quadraticMap c).iterate _).continuous
    (invariant hc hi (hb.trans hj)) (period P b j)
  rw [← period_split P hi.le hb,iterate_mul]
  exact (hu.eventually_mem (hk (h.matching hc hi hb hj).1)).mono he

theorem at_mark (hc : c ∈ P.X i n) (hi : i ≤ j) (hj : j ≤ n) :
    minimalPeriod (quadraticMap c) (tip P i j c) = period P i j ∧
    P.mark i j c ≠ 1 ∧ (1 < ‖P.mark i j c‖ ∨
      j = n ∧ c = (P.drop i).root (j-i) ∧ P.mark i j c = rotation (P.angle j)) := by
  obtain ⟨_,_,ht,hn,hu⟩ := finite_mark (P.drop i).main.2 hc (Nat.sub_le_sub_right hj i)
  refine ⟨ht,hn,hu.imp_right fun h => ⟨by have := h.1; omega, h.2.1,?_⟩⟩
  rw [P.angle_drop,Nat.add_sub_of_le hi] at h
  exact h.2.2

end LeanLibrary.StraightenedOrbits
