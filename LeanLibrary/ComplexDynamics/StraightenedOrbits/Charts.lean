module

public import LeanLibrary.ComplexDynamics.StraightenedOrbits.Address

/-! StraightenedOrbits — Charts. -/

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

/-- The block ends just before label b. On every deeper copy this
is a genuine quadratic-like restriction, also at the last root. -/
theorem off_root (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    c ∈ levelLocus (P.drop i).sectors (b-i-1) ∧ c ≠ (P.drop i).root (b-i-1) :=
  earlier_level (P.drop i).main.2 hc (by omega)

theorem chart_iff (hi : i < b) :
    Chart P i b c e Φ ↔ Realizes
      ((quadraticMap c)^[chainPeriod (P.drop i).angle (b-i-1+1)])
      (valueSet (P.drop i).sectors (b-i-1) c) e Φ := by
  rw [show b-i-1+1 = b-i by omega]
  rfl

theorem chart_exists (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    ∃ Φ, Chart P i b c (P.straighten i b c) Φ := by
  obtain ⟨hl,hn⟩ := off_root hc hi hb
  obtain ⟨e,Φ,hΦ,_⟩ := value_chart hl hn
  exact ⟨Φ,(chart_iff hi).mpr (by rw [Plane.straighten,chart_level hl hn hΦ]; exact hΦ)⟩

theorem Chart.parameter (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    P.straighten i b c = e ∧ Φ c = e ∧ e ∈ P.X b n := by
  obtain ⟨hl,hn⟩ := off_root hc hi hb
  have g := (chart_iff hi).mp h
  have he : P.straighten i b c = e := chart_level hl hn g
  refine ⟨he,(old_vertex hl hn g.topological).1,?_⟩
  rw [← P.image hi hb]
  exact ⟨c,hc,he⟩

theorem connected_small (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    IsConnected (small P i b c) := by
  obtain ⟨hl,hn⟩ := off_root hc hi hb
  obtain ⟨_,_,_,_,_,G,ht⟩ := little_data hl hn
  rw [small,value_eq G]
  exact (LeanLibrary.ReturnConnectivity.connected_iff_critical G.piece).mpr ht

/-- Two hybrid charts, including any prescribed-boundary version, agree
on the entire small filled set, without a repelling-point assumption. -/
theorem Chart.agreement {u : ℂ} (h : Chart P i b c e Φ) (g : Chart P i b c u Ψ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    e = u ∧ EqOn Φ Ψ (small P i b c) :=
  Realizes.unique h (connected_small hc hi hb) g

theorem invariant (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ n) :
    MapsTo ((quadraticMap c)^[period P i b]) (small P i b c) (small P i b c) := by
  obtain ⟨hl,hn⟩ := off_root hc hi hb
  have h := value_invariant hl hn
  rw [show b-i-1+1 = b-i by omega] at h
  exact h

end LeanLibrary.StraightenedOrbits
