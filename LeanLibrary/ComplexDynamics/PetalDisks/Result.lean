module

public import LeanLibrary.ComplexDynamics.PetalDisks.Height
public import LeanLibrary.ComplexDynamics.PetalDisks.Small
public import LeanLibrary.ComplexDynamics.PetalDisks.Step
public import LeanLibrary.ComplexDynamics.PetalDisks.Chart
public import LeanLibrary.ComplexDynamics.PetalDisks.Distance
public import LeanLibrary.ComplexDynamics.PetalDisks.Inverse
public import LeanLibrary.ComplexDynamics.PetalDisks.Disk
public import LeanLibrary.ComplexDynamics.PetalDisks.Regular
public import LeanLibrary.ComplexDynamics.PetalDisks.Threshold

public section
noncomputable section

namespace LeanLibrary.PetalDisks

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

variable {h : ℂ → ℂ} {z : ℂ} {n : ℕ} {R : ℝ}

theorem deep_disk (hh : h ∈ baseClass) (hr : 0 < R) (hd : deepEnough R n)
    (ht : 27/2 + n ≤ height z) : MapsTo (stepChart h z) (ball 0 R) petal := by
  obtain ⟨hn,hs,hb⟩ := deep_small hr hd ht
  intro u hu
  have he := step_near (step_bound hh hs) hu
  obtain ⟨hv,hl⟩ := step_separation hn hb he
  exact disk_height hr hd ht (inverse_drift hr hn hv hl he)

theorem orbit_disk (hh : h ∈ baseClass) (hz : z ∈ petal) (hr : 0 < R)
    (hd : deepEnough R n) :
    stepVec h (h^[n] z) ≠ 0 ∧ MapsTo (stepChart h (h^[n] z)) (ball 0 R) petal := by
  obtain ⟨hp,ht⟩ := orbit_height hh hz n
  exact ⟨step_ne hh hp,deep_disk hh hr hd ht⟩

end LeanLibrary.PetalDisks
