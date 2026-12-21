module

public import LeanLibrary.ComplexDynamics.PetalProjection.Start
public import LeanLibrary.ComplexDynamics.PetalProjection.Analytic
public import LeanLibrary.ComplexDynamics.PetalProjection.Fiber
public import LeanLibrary.ComplexDynamics.PetalProjection.Positive
public import LeanLibrary.ComplexDynamics.PetalProjection.Interval
public import LeanLibrary.ComplexDynamics.PetalProjection.Iterate
public import LeanLibrary.ComplexDynamics.PetalProjection.Trace
public import LeanLibrary.ComplexDynamics.PetalProjection.End
public import LeanLibrary.ComplexDynamics.PetalProjection.Uniqueness
public import LeanLibrary.ComplexDynamics.PetalProjection.SameProjection

public section
noncomputable section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

variable {f : ℂ → ℂ} {V : Set ℂ} {a y : ℂ} {m : ℕ}

theorem strip_orbit (P : PetalData f V) (ha : a ∈ P.region)
    (hm : P.coord a + m ∈ band P.width) :
    Segment f P.region a m ∧ ∀ j ≤ m, P.coord (f^[j] a) = P.coord a + j := by
  have hb : ∀ j ≤ m, P.coord a + j ∈ band P.width :=
    fun _ hj => band_segment (P.maps ha) hm hj
  apply band_trace P hb
  intro j hj
  have he := band_iterate P (translation P) (w := P.coord a) (m := j)
    (fun k hk => hb k (hk.trans hj))
  rwa [P.left ha] at he

theorem reach (P : PetalData f V) (ha : LeftPoint P a)
    (hy : y ∈ P.region) (hr : 1/2 < (P.coord y).re) (hp : project P y = project P a) :
    ∃! n : ℕ, Shift P a y n := by
  obtain ⟨n,he⟩ := shift_nat ha.2.2 hr ((project_fiber P a y).mp hp)
  have hb : P.coord a + n ∈ band P.width := by rw [← he]; exact P.maps hy
  obtain ⟨hs,hc⟩ := strip_orbit P ha.1 hb
  have hm := P.left (hs n le_rfl)
  rw [hc n le_rfl] at hm
  have h := shift_endpoint P hy he hm.symm hs
  exact ⟨n,h,fun _ hn => shift_unique P hn h⟩

end LeanLibrary.PetalProjection
