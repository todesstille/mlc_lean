module

public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Complement
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Frontier
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Exclude
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Condition
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Trivial
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Small

public section
noncomputable section

namespace LeanLibrary.ParameterRayCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore LeanLibrary.FiniteFrontierTests
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected

variable {x y : ℂ}

theorem separating_pair_test (hx : x ∈ mandelbrotSet) (hy : y ∈ mandelbrotSet)
    (hs : RaySeparates x y) :
    ∃ W : Set ℂ, IsOpen W ∧ (mandelbrotSet ∩ frontier W).Finite ∧ x ∈ W ∧ y ∉ closure W := by
  obtain ⟨u,v,r,hu,hv,_,hl,hr,ha,hb,hn⟩ := hs
  have hc := (trace_closed hu hl).union (trace_closed hv hr)
  have he : ∀ z ∈ mandelbrotSet, z ≠ r → z ∉ closedTrace u r ∪ closedTrace v r :=
    fun _ hz h k => Or.elim k (away_from_trace hu hz h) (away_from_trace hv hz h)
  have hi := cut_edge (x := x) hc
  exact cut_criterion hc (he x hx ha) (he y hy hb) he hi (cut_excludes hi (he y hy hb) hn)

theorem local_at_pair_fiber (hx : x ∈ mandelbrotSet) (hf : rayPairFiber x ⊆ {x}) :
    ConnectedAtPoint mandelbrotSet x := by
  apply finite_frontier_connected isCompact_mandelbrotSet mandelbrot_connected.isPreconnected hx
  intro y hy hn
  apply separating_pair_test hx hy
  by_contra he
  exact hn (Set.mem_singleton_iff.mp (hf ⟨hy,he⟩))

theorem local_by_shrinking {K : ℕ → Set ℂ} (hm : x ∈ mandelbrotSet) (hx : ∀ i, x ∈ K i)
    (hb : ∀ i, Bornology.IsBounded (K i)) (hd : Tendsto (fun i => diam (K i)) atTop (𝓝 0))
    (hs : ∀ i, ∀ y ∈ mandelbrotSet, y ∉ K i → RaySeparates x y) :
    ConnectedAtPoint mandelbrotSet x :=
  local_at_pair_fiber hm (pair_fiber_singleton hs (small_diameters hx hb hd))

end LeanLibrary.ParameterRayCuts
