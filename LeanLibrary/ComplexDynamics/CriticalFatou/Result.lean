module

public import LeanLibrary.ComplexDynamics.CriticalFatou.Half
public import LeanLibrary.ComplexDynamics.CriticalFatou.Connected
public import LeanLibrary.ComplexDynamics.CriticalFatou.Region
public import LeanLibrary.ComplexDynamics.CriticalFatou.Rate
public import LeanLibrary.ComplexDynamics.CriticalFatou.Attraction
public import LeanLibrary.ComplexDynamics.CriticalFatou.Entry
public import LeanLibrary.ComplexDynamics.CriticalFatou.Absorb
public import LeanLibrary.ComplexDynamics.CriticalFatou.Normalize
public import LeanLibrary.ComplexDynamics.CriticalFatou.Marks
public import LeanLibrary.ComplexDynamics.CriticalFatou.Boundary

public section
noncomputable section

namespace LeanLibrary.CriticalFatou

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

variable {h : ℂ → ℂ} {z : ℂ}

theorem funnel_escape (hh : h ∈ baseClass) (hz : z ∈ funnel h) : Escapes h z := by
  have hp : h z ∈ petal := high_open.2 hz.2
  exact escape_preimage (base_data hh).zero
    (converges_on_petal (fun n => petal_iterated hh hp n))

theorem critical_fatou (hh : h ∈ baseClass) : ∃ Φ, CriticalCoordinate h Φ := by
  obtain ⟨ho,hc,hs,hf⟩ := region_properties hh (petal_connected petal_as_image)
  obtain ⟨R,φ,_,ha,_⟩ := parabolic_petal hh
  have ht : ∀ z ∈ criticalRegion h, Escapes h z :=
    fun _ hz => funnel_escape hh (hf hz)
  have he := region_absorbed hh ho hs hf ht R
  obtain ⟨Ψ,hΨ,hn⟩ := normalize_at_value (abel_extension ha he (backward_compatible ha))
  exact ⟨Ψ,hc,hs,hΨ,hn,ht⟩

theorem critical_normalization (hh : h ∈ baseClass) :
    ∃ Φ, CriticalCoordinate h Φ ∧ (0 : ℂ) ∈ frontier (criticalRegion h) ∧
      ∀ n, post h n ∈ criticalRegion h ∧ Φ (post h n) = 1 + n := by
  obtain ⟨Φ,hΦ⟩ := critical_fatou hh
  exact ⟨Φ,hΦ,zero_on_boundary hΦ,coordinate_marks hΦ⟩

end LeanLibrary.CriticalFatou
