module

public import LeanLibrary.ComplexDynamics.StraightenedOrbits.Vertices

/-! StraightenedOrbits — Result. -/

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

/-- Both return maps act at a single matched mark. The derivatives
are exactly the two multipliers entering the cost comparison. -/
structure PairAt (f g : ℂ → ℂ) (x y lam μ : ℂ) (Φ : ℂ ≃ₜ ℂ) : Prop where
  qc : PlaneQC Φ
  match_pt : Φ x = y
  first : AnalyticAt ℂ f x
  second : AnalyticAt ℂ g y
  left : f x = x
  right : g y = y
  derivative : deriv f x = lam
  derivative' : deriv g y = μ
  repelling : 1 < ‖lam‖
  repelling' : 1 < ‖μ‖
  germ : ∀ᶠ z in 𝓝 x, Φ (f z) = g (Φ z)

theorem Chart.repelling_pair (h : Chart P i b c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b) (hb : b ≤ j) (hj : j < n) :
    PairAt ((quadraticMap c)^[period P i j]) ((quadraticMap e)^[period P b j])
      (tip P i j c) (tip P b j e) (P.mark i j c) (P.mark b j e) Φ := by
  obtain ⟨hl,_,h₁⟩ := at_mark hc (hi.le.trans hb) hj.le
  obtain ⟨hr,_,h₂⟩ := at_mark (h.parameter hc hi (hb.trans hj.le)).2.2 hb hj.le
  have ha (u : ℂ) (a : ℕ) (z : ℂ) : AnalyticAt ℂ ((quadraticMap u)^[a]) z :=
    ((differentiable_quadraticMap u).iterate _).analyticAt _
  refine ⟨(Realizes.plane h),(h.matching hc hi hb hj.le).2,ha _ _ _,ha _ _ _,?_,?_,rfl,rfl,
    h₁.resolve_right (fun hs => hj.ne hs.1),h₂.resolve_right (fun hs => hj.ne hs.1),
    h.germ hc hi hb hj.le⟩
  · rw [← hl]; exact (isPeriodicPt_minimalPeriod _ _).eq
  · rw [← hr]; exact (isPeriodicPt_minimalPeriod _ _).eq

end LeanLibrary.StraightenedOrbits
