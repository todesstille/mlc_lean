module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Preimage
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Model
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Univalent
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Petal
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Gain
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Real
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Coefficient
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.High
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Open
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Capture
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Forward
public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Analytic

public section
noncomputable section

namespace LeanLibrary.CriticalNeighborhood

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

variable {h : ℂ → ℂ} {z : ℂ}

theorem large_univalence (hh : h ∈ baseClass) : InjOn h (ball 0 (3/20)) := by
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨φ,hφ,hf⟩
  · exact quadratic_injective.mono (ball_subset_ball (by norm_num))
  · have hr : Represents h φ := ⟨hφ,hf⟩
    exact larger_injective (φ := φ) (fun _ hw =>
      larger_model hr (fun _ hv => larger_preimage (normal_schlicht hφ) hv) hw)

theorem base_advance (hh : h ∈ baseClass) (hz : z ∈ petal) :
    height z + 1 ≤ height (h z) := by
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨φ,hφ,hf⟩
  · obtain ⟨hn,hb⟩ := petal_bound hz
    obtain ⟨hd,hr⟩ := quad_re (quad_argument hb)
    linarith [quad_identity hn hd]
  · exact (advance hφ hf hz).2

theorem captured (hh : h ∈ baseClass) : petal ⊆ funnel h :=
  capture_petal (fun _ hz => petal_bound hz) (fun _ hz => base_advance hh hz)

theorem neighborhood (hh : h ∈ baseClass) :
    IsOpen (funnel h) ∧ criticalValue ∈ funnel h ∧ InjOn h (funnel h) ∧
    AnalyticOnNhd ℂ h (funnel h) ∧ MapsTo h (funnel h) (funnel h) :=
  ⟨funnel_open hh high_open.1,captured hh (show criticalValue ∈ petal from value_height.ge),
    (large_univalence hh).mono inter_subset_left,funnel_analytic hh,
    (funnel_cycle (captured hh) high_open.2).2.1⟩

end LeanLibrary.CriticalNeighborhood
