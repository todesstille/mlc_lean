module

public import LeanLibrary.ComplexDynamics.PetalEntry.Gain
public import LeanLibrary.ComplexDynamics.PetalEntry.Tail
public import LeanLibrary.ComplexDynamics.PetalEntry.Sequence
public import LeanLibrary.ComplexDynamics.PetalEntry.Diverges
public import LeanLibrary.ComplexDynamics.PetalEntry.Iterate
public import LeanLibrary.ComplexDynamics.PetalEntry.Inside
public import LeanLibrary.ComplexDynamics.PetalEntry.Inverse
public import LeanLibrary.ComplexDynamics.PetalEntry.Squeeze
public import LeanLibrary.ComplexDynamics.PetalEntry.Entrance

public section
noncomputable section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

variable {h : ℂ → ℂ} {z : ℂ} {R : ℝ}

theorem gain (hh : h ∈ baseClass) (hs : ‖z‖ ≤ radius) (hn : z ≠ 0) :
    (transit h z).re + 1/2 ≤ (transit h (h z)).re :=
  half_gain hs (infinity_error hh hs hn).2

theorem escape_abscissa (hh : h ∈ baseClass) (ht : Escapes h z) :
    Tendsto (abscissa h z) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small_tail ht)
  exact growth_atTop ⟨N,growth_from (fun i hi => abscissa_step (h := h) (z := z) (i := i)
    (gain hh (hN i hi) (ht.1 i)))⟩

theorem enters (hh : h ∈ baseClass) (ht : Escapes h z) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, h^[n] z ∈ attracting h R :=
  entry_tail (escape_abscissa hh ht) R

theorem plane_invariant (hh : h ∈ baseClass) (hr : outerRadius < R) :
    MapsTo h (attracting h R) (attracting h R) :=
  fun {_} hz => (plane_gain hr hh hz (fun _ hs hn => gain hh hs hn)).1

theorem attracts (hh : h ∈ baseClass) (hr : outerRadius < R) (hz : z ∈ attracting h R) :
    Escapes h z := by
  have hm : ∀ n : ℕ, h^[n] z ∈ attracting h R :=
    fun n => ((plane_invariant hh hr).iterate n) hz
  have hn := fun n => (attracting_size hh hr (hm n)).1
  have hs : ∀ i ≥ 0, abscissa h z i + 1/2 ≤ abscissa h z (i+1) :=
    fun i _ => abscissa_step (gain hh (attracting_size hh hr (hm i)).2 (hn i))
  have ht := growth_atTop (u := abscissa h z) ⟨0,growth_from hs⟩
  refine ⟨hn,abscissa_limit ht ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hp
  exact large_abscissa_small hh hp

end LeanLibrary.PetalEntry
