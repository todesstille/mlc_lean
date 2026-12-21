module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem limit_identity {c z : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {s : ℕ → ℕ}
    (h : RootChain c F) (hs : LocalLimit F s g) (hz : z ∈ unitBall)
    (ht : Tendsto (fun n => F (s n + 1) z) atTop (𝓝 (g z))) :
    g z ^ 2 = g (z^2) - c*z^2 := by
  -- BEGIN PROOF
  have hl := ht.pow 2
  have hr : Tendsto (fun n => F (s n) (z^2) - c*z^2) atTop (𝓝 (g (z^2) - c*z^2)) :=
    (hs.converges (z^2) (disk_square hz)).sub tendsto_const_nhds
  have he : (fun n => F (s n + 1) z ^ 2) = (fun n => F (s n) (z^2) - c*z^2) :=
    funext fun n => h.step (s n) z hz
  rw [← he] at hr
  exact tendsto_nhds_unique hl hr
  -- END PROOF

end LeanLibrary.ExternalSeries
