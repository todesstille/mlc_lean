module

public import LeanLibrary.ComplexDynamics.PhysicalDirichlet.Torus

/-! PhysicalDirichlet — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalDirichlet

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

open LeanLibrary.MarkedLogTransfer LeanLibrary.PeriodExtension LeanLibrary.PeriodIntegrals
open LeanLibrary.DirichletReplacement LeanLibrary.TileMeans
variable {ι : Type*} {D : ι → Set ℂ} {M L : ℂ} {B : ℝ} {E : ℂ → ℂ →L[ℝ] ℂ}

open LeanLibrary.KoenigsGerms LeanLibrary.Surgery LeanLibrary.ExteriorSheets
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks LeanLibrary.ExteriorLogarithm
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes LeanLibrary.ExternalSeries
open LeanLibrary.FirstPhaseDisks LeanLibrary.SheetRayFormula LeanLibrary.OppositeLanding
open LeanLibrary.RationalSatelliteChains LeanLibrary.TrappedReturn LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.SignedPhaseGeometry LeanLibrary.DynamicalRays
variable {P : Plane} {i j b₀ n : ℕ} {u v₀ U V : ℂ → ℂ} {A Φ : ℂ ≃ₜ ℂ} {c e : ℂ}

def cells (e : ℂ) (p : ℕ) (M : ℂ) (V : ℂ → ℂ) (A : ℂ ≃ₜ ℂ)
    (d : Family e p M V (seriesAt e)) := A '' domain d

/-- Lemma 5.1 for any marked hybrid, including a common chart chosen
for a whole block. The extensions are the only energy input. -/
theorem on_chart (h : Chart P i b₀ c e Φ) (hx : c ∈ P.X i n) (he : e ∈ P.X b₀ n)
    (hi : i < b₀) (hb : b₀ < j) (hj : j < n)
    (hf : Free (P.drop b₀).sectors (n-b₀) e) (hq : SheetRayFormula.minimum ≤ P.q b₀)
    (hv : Linear ((quadraticMap c)^[period P i j]) (tip P i j c) (P.mark i j c) u v₀)
    (hV : Linear ((quadraticMap e)^[period P b₀ j]) (tip P b₀ j e) (P.mark b₀ j e) U V)
    (hm : Complex.exp M = P.mark b₀ j e) (hl : Complex.exp L = P.mark i j c)
    (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v₀) A M L)
    (hc : Budget A.symm (cells e (period P b₀ j) M V A) (B*M.re)) : Pair L M (B/Real.pi) := by
  obtain ⟨hg,hn⟩ := MarkedSheetEstimate.distinct he hb hj.le
  have hh := chosen_chart hg
  have hy := critical_value hg
  have hu := Tuning.cycle_filled (period_pos P b₀ j) (show IsPeriodicPt (quadraticMap e)
    (period P b₀ j) (tip P b₀ j e) from StabilizedBranches.returns hV)
  have hp : SheetRayFormula.minimum ≤ ((P.drop b₀).angle 0).den := by
    rw [P.angle_drop,Nat.add_zero]
    exact hq
  have hB (d : Family e (period P b₀ j) M V (seriesAt e)) :
      Bornology.IsBounded (A '' domain d) := by
    obtain ⟨_,hg'⟩ := formula hf.shape hg hp hf.orbit
      (hf.cycle (j-b₀) (Nat.sub_le_sub_right hj.le b₀)) hV hm d
    exact (hg'.bounded.isCompact_closure.image A.continuous).isBounded.subset
      (image_mono subset_closure)
  obtain ⟨E,hE,hk⟩ := PhysicalLiftSupport.support hh (beta_lands hg).1 hy hu hn
    (period_pos P b₀ j) hV hv (h.matching hx hi hb.le hj.le).2 (Realizes.plane h)
    (Realizes.hybrid h).trace (Realizes.compact h) (Realizes.topological h).filled_image hm hl ha
  let := ExteriorSheets.countable hh hy hV hm
  exact extension (log_positive hl hv.expands) (log_positive hm hV.expands) ha.inverse hE
    (PhysicalLiftSupport.separate (ExteriorSheets.separate hh hy hV hm) ha.inverse) hB hk hc

end LeanLibrary.PhysicalDirichlet
