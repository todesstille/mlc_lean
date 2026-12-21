module

public import LeanLibrary.ComplexDynamics.Tuning.ChartInfinity

/-! Positive orientation in external coordinates for nested filled sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.HybridRigidity LeanLibrary.DirectMotion
open LeanLibrary.RayReciprocity LeanLibrary.KernelEdges LeanLibrary.ClosedRay
open LeanLibrary.PositiveOrientation LeanLibrary.RayOrder LeanLibrary.DynamicalRays
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.Surgery Bornology
variable {E : ℂ → ℂ} {L : ℂ × ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Classical in
def diskTransfer (c d : ℂ) (H : ℂ ≃ₜ ℂ) :=
  update (diskCoord (seriesAt d) ∘ H ∘ externalPoint (seriesAt c)) 0 0

theorem disk_transfer_eq (hz : z ≠ 0) :
    diskTransfer c d H z = diskCoord (seriesAt d) (H (externalPoint (seriesAt c) z)) :=
  update_of_ne hz _ _

theorem oriented_transfer (hc : c ∈ mandelbrotSet) (hd : d ∈ mandelbrotSet)
    (hh : PlaneQC H) (ho : MapsTo H (outside c) (outside d))
    (hx : x ∈ filled c) (hy : H x ∈ filled d) : DirectDisk (diskTransfer c d H) := by
  let E := diskTransfer c d H
  let p := externalPoint (seriesAt c)
  have h0 : E 0 = 0 := by simp [E,diskTransfer]
  have ca := chosen_chart hc
  have cb := chosen_chart hd
  have ha : MapsTo p puncturedBall (outside c) := ca.bijective.mapsTo
  have he (z : ℂ) (hz : z ∈ puncturedBall) : E z = diskCoord (seriesAt d) (H (p z)) :=
    disk_transfer_eq (disk_ne hz)
  have hm : MapsTo E puncturedBall puncturedBall := by
    intro z hz
    rw [he _ hz]
    exact coord_maps cb (ho (ha hz))
  have hi (z : ℂ) (hz : z ∈ puncturedBall) : externalPoint (seriesAt d) (E z) = H (p z) := by
    rw [he _ hz,(inverse_on cb).2 (ho (ha hz))]
  have hp := (analytic_external ca.toExternalSeries).continuousOn
  have ht : ContinuousOn E puncturedBall :=
    ((coord_analytic cb).continuousOn.comp (H.continuous.comp_continuousOn hp)
      (ho.comp ha)).congr he
  change DirectDisk E
  refine ⟨h0,?_,?_,?_,?_⟩
  · intro z hz
    by_cases hn : z = 0
    · rw [hn,h0]; exact mem_ball_self one_pos
    exact (hm ⟨hz,hn⟩).1
  · intro z hz
    by_cases hn : z = 0
    · subst z
      exact (continuousAt_update_same.mpr ((chart_zero cb).comp
        ((homeo_infinity H).comp (series_pole ca)))).continuousWithinAt
    exact (ht.continuousAt (punctured_open.mem_nhds ⟨hz,hn⟩)).continuousWithinAt
  · intro a ha' b hb' hab
    by_cases h1 : a = 0
    · subst a
      by_contra hb
      exact disk_ne (hm ⟨hb',Ne.symm hb⟩) (hab.symm.trans h0)
    by_cases h2 : b = 0
    · subst b
      exact (disk_ne (hm ⟨ha',h1⟩) (hab.trans h0)).elim
    apply ca.bijective.injOn ⟨ha',h1⟩ ⟨hb',h2⟩
    exact H.injective ((hi a ⟨ha',h1⟩).symm.trans
      ((congrArg (externalPoint (seriesAt d)) hab).trans (hi b ⟨hb',h2⟩)))
  · obtain ⟨A,hA,hA'⟩ := direct_centered hh x
    obtain ⟨B,hB,hB'⟩ := disk_log_exists ca.toExternalSeries hx
    obtain ⟨C,hC,hC'⟩ := disk_log_exists cb.toExternalSeries hy
    have hn (z : ℂ) (hz : z ∈ puncturedBall) : p z ≠ x :=
      fun h => outside_iff.mp (ha hz) (h.symm ▸ hx)
    have hmp : MapsTo p puncturedBall ({x}ᶜ : Set ℂ) := fun _ hz => hn _ hz
    refine ⟨_,((hC.comp ht fun _ hz => (hm hz).1).sub (hA.comp hp hmp)).sub
      (hB.mono sdiff_subset),fun z hz => ?_⟩
    change Complex.exp (C (E z) - A (p z) - B z) = _
    simp only [Complex.exp_sub,hC' _ (hm hz),hi _ hz,hA' _ (hn _ hz),hB' z hz]
    have hn1 := sub_ne_zero.mpr (hn _ hz)
    have hn2 := sub_ne_zero.mpr (H.injective.ne (hn _ hz))
    change (H (p z) - H x) * E z / ((H (p z) - H x)/(p z-x)) / ((p z-x)*z) = E z / z
    field_simp

end LeanLibrary.Tuning
