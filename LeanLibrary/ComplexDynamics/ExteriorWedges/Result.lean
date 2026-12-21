module

public import LeanLibrary.ComplexDynamics.ExteriorWedges.Entrance

/-! ExteriorWedges — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorWedges

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

open LeanLibrary.NegligibleSeams

open LeanLibrary.SchlichtDiskBounds LeanLibrary.CanonicalFixedMarks
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected
variable {r δ ε : ℝ} {β : ℂ}

/-- Almost every escaping class on the linearization torus visits
the model polygon once from *each* sufficiently late representative. -/
theorem late_visits (h : ExteriorChart c G) (hl : Lands G 1 β)
    (hu : u ∈ filled c) (hn : u ≠ β) {p : ℕ}
    (hv : Linear ((quadraticMap c)^[p]) u a U V) (hm : Complex.exp M = a) :
    ∀ᵐ z : ℂ, z ∉ stays M V (filled c) →
      ∀ᶠ n in atTop, ∃! m : ℕ, (quadraticMap c)^[m] (representative M V n z) ∈ cell G := by
  have ht := hv.inverse.continuousAt.tendsto
  rw [hv.center] at ht
  obtain ⟨r,hr⟩ := far_left
    ((ht.eventually (near_filled h hl hu hn)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs⟩ := uniform_stays hv hm (fun w => filled_iter_iff c w p)
  have hM := log_positive hm hv.expands
  filter_upwards [avoids hv hM h] with z hz he
  filter_upwards [hz,retreat_more hM z r,retreat_more hM z s] with n hh h₁ h₂
  have ho : representative M V n z ∈ outside c :=
    outside_iff.mpr (fun hw => he ((hs z n h₂).mpr hw))
  exact visit_exists h (hr _ h₁ ho) hh

/-- Adjacent representatives give the same visiting point. The time
changes by the full period, irrespective of how large it is. -/
theorem coherent_visits (h : ExteriorChart c G) {p : ℕ}
    (hv : Linear ((quadraticMap c)^[p]) u a U V) (hm : Complex.exp M = a) (z : ℂ) :
    ∀ᶠ n in atTop, ∀ k l : ℕ, (quadraticMap c)^[k] (representative M V n z) ∈ cell G →
      (quadraticMap c)^[l] (representative M V (n+1) z) ∈ cell G →
      l = k+p ∧ (quadraticMap c)^[l] (representative M V (n+1) z) =
        (quadraticMap c)^[k] (representative M V n z) := by
  obtain ⟨r,hr⟩ := back_step hv hm
  filter_upwards [retreat_more (log_positive hm hv.expands) z r] with n hh k l hk hl
  have he : (quadraticMap c)^[k+p] (representative M V (n+1) z) =
      (quadraticMap c)^[k] (representative M V n z) := by
    rw [iterate_add_apply,hr z n hh]
  have h₁ := unique_time h hl (show (quadraticMap c)^[k+p] _ ∈ cell G by rwa [he])
  exact ⟨h₁,by rwa [h₁]⟩

end LeanLibrary.ExteriorWedges
