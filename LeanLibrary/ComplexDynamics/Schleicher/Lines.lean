module

public import LeanLibrary.ComplexDynamics.Tuning.WholeLocus
public import LeanLibrary.ComplexDynamics.ParameterRayCuts.Result

/-! Rational parameter fibers for the quadratic family. Both kinds of
separation lines from Schleicher, math/9902155, Definitions 3.1–3.2. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}

/-- A ray pair has a single common tip. A crossing uses a simple arc
whose open part lies inside M and hence in one interior component. -/
def Connector (r s : ℂ) (J : Set ℂ) : Prop :=
  (r = s ∧ J = {r}) ∨ ∃ f : unitInterval → ℂ, Continuous f ∧ Injective f ∧
    f 0 = r ∧ f 1 = s ∧ (∀ t, t ≠ 0 → t ≠ 1 → f t ∈ interior mandelbrotSet) ∧
    J = range f

def Line (B : Set ℂ) : Prop :=
  ∃ (a b : ℚ) (r s : ℂ) (J : Set ℂ), direction a ≠ direction b ∧
    ParameterLands (direction a) r ∧ ParameterLands (direction b) s ∧ Connector r s J ∧
    B = closedTrace (direction a) r ∪ closedTrace (direction b) s ∪ J

def Separates (x y : ℂ) : Prop :=
  ∃ B, Line B ∧ x ∉ B ∧ y ∉ B ∧ y ∉ connectedComponentIn Bᶜ x

def fiber (x : ℂ) := {y ∈ mandelbrotSet | ¬ Separates x y}

theorem mem_fiber (hx : x ∈ mandelbrotSet) : x ∈ fiber x := by
  refine ⟨hx,?_⟩
  rintro ⟨B,_,hx,_,h⟩
  exact h (mem_connectedComponentIn hx)

theorem Connector.compact (h : Connector r s B) : IsCompact B := by
  rcases h with ⟨_,rfl⟩ | ⟨f,hf,_,_,_,_,rfl⟩
  · exact isCompact_singleton
  · exact isCompact_range hf

theorem Connector.edge (h : Connector r s B) (hx : x ∈ frontier mandelbrotSet)
    (hb : x ∈ B) : x = r ∨ x = s := by
  rcases h with ⟨_,rfl⟩ | ⟨f,_,_,hf,hg,hi,rfl⟩
  · exact Or.inl hb
  obtain ⟨t,rfl⟩ := hb
  by_cases h0 : t = 0
  · exact Or.inl (h0 ▸ hf)
  by_cases h1 : t = 1
  · exact Or.inr (h1 ▸ hg)
  exact (hx.2 (hi t h0 h1)).elim

theorem Line.closed (h : Line B) : IsClosed B := by
  obtain ⟨a,b,r,s,J,_,ha,hb,hj,rfl⟩ := h
  exact ((trace_closed (direction_norm _) ha).union
    (trace_closed (direction_norm _) hb)).union hj.compact.isClosed

/-- The cut on the *frontier* has at most two points, even when the
line contains a whole interior arc. -/
theorem Line.finite_edge (h : Line B) : (frontier mandelbrotSet ∩ B).Finite := by
  obtain ⟨a,b,r,s,J,_,_,_,hj,rfl⟩ := h
  apply (finite_singleton s |>.insert r).subset
  rintro z ⟨hz,he⟩
  have hm := isClosed_mandelbrotSet.frontier_subset hz
  rcases he with (ha | hb) | hc
  · exact Or.inl (by_contra fun hn => away_from_trace (direction_norm _) hm hn ha)
  · exact Or.inr (show z = s from by_contra fun hn => away_from_trace (direction_norm _) hm hn hb)
  · exact hj.edge hz hc

theorem frontier_local (hx : x ∈ frontier mandelbrotSet) (hf : fiber x ⊆ {x}) :
    ConnectedAtPoint (frontier mandelbrotSet) x := by
  apply finite_frontier_connected (isCompact_mandelbrotSet.of_isClosed_subset
    isClosed_frontier isClosed_mandelbrotSet.frontier_subset)
    mandelbrot_frontier_connected.isPreconnected hx
  intro y hy hn
  have hs : Separates x y := by
    by_contra he
    exact hn (hf ⟨isClosed_mandelbrotSet.frontier_subset hy,he⟩)
  obtain ⟨B,hB,hx',hy',hh⟩ := hs
  have he := cut_edge (x := x) hB.closed
  exact ⟨_,hB.closed.isOpen_compl.connectedComponentIn,
    hB.finite_edge.subset (inter_subset_inter_right _ he),mem_connectedComponentIn hx',
    cut_excludes he hy' hh⟩

end LeanLibrary.Schleicher
