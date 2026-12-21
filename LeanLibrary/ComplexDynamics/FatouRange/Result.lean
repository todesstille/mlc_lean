module

public import LeanLibrary.ComplexDynamics.FatouRange.Holomorphic
public import LeanLibrary.ComplexDynamics.FatouRange.Univalent
public import LeanLibrary.ComplexDynamics.FatouRange.Unit
public import LeanLibrary.ComplexDynamics.FatouRange.Derivative
public import LeanLibrary.ComplexDynamics.FatouRange.Lower
public import LeanLibrary.ComplexDynamics.FatouRange.Target
public import LeanLibrary.ComplexDynamics.FatouRange.Cover
public import LeanLibrary.ComplexDynamics.FatouRange.Image
public import LeanLibrary.ComplexDynamics.FatouRange.Bounds
public import LeanLibrary.ComplexDynamics.FatouRange.Threshold

public section
noncomputable section

namespace LeanLibrary.FatouRange

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

variable {h Φ : ℂ → ℂ} {z : ℂ} {R : ℝ} {n : ℕ}

theorem viewed_disk (hc : CriticalCoordinate h Φ) (hz : z ∈ petal) (hr : 13 ≤ R)
    (hn : stepVec h z ≠ 0) (hm : MapsTo (stepChart h z) (ball 0 R) petal) :
    AbelDisk (viewed h Φ z) 0 1 R := by
  obtain ⟨h0,h1⟩ := view_unit hc hz
  exact ⟨by linarith,view_analytic hc hm,view_injective hc hn hm,by norm_num,by simp [h0,h1]⟩

theorem range_estimate (hh : h ∈ baseClass) (hc : CriticalCoordinate h Φ)
    (hz : z ∈ petal) (hr : 13 ≤ R) (hd : deepEnough R n) :
    ‖speed h Φ (h^[n] z) - 1‖ ≤ 4/R ∧
    ball (Φ z + n) (R/8) ⊆ Φ '' criticalRegion h := by
  have hp := (orbit_height hh hz n).1
  have hr' : 0 < R := by linarith
  obtain ⟨hn,hm⟩ := orbit_disk hh hz hr' hd
  obtain ⟨he,hf⟩ := disk_estimate hr (viewed_disk hc hp hr hn hm)
  have hl := derivative_half hr he
  have hcov := cover_view hr' hf hl (fun _ hy => small_normalized hr' hl hy)
  rw [(view_unit hc hp).1,hc.abel.iterate_apply (hc.contains hz) n] at hcov
  rw [view_derivative hc hp] at he
  exact ⟨he,hcov.trans (view_range hc hm)⟩

theorem speed_limit (hh : h ∈ baseClass) (hc : CriticalCoordinate h Φ) (hz : z ∈ petal) :
    Tendsto (fun n : ℕ => speed h Φ (h^[n] z)) atTop (𝓝 1) := by
  apply eventual_speed_limit
  intro r hr
  filter_upwards [eventually_deep r] with i hi
  exact (range_estimate hh hc hz hr hi).1

end LeanLibrary.FatouRange
