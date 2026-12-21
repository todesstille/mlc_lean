module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Align
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Parent
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Capture
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Inverse
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Power
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Ratio
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Arc
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Trace
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Velocity

public section
noncomputable section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

variable {p k : ℕ} {a b c z l : ℂ} {F G : ℂ → ℂ}

theorem branch_ratio (hp : 0 < p) (hk : 1 < k)
    (hz : minimalPeriod (quadraticMap c) z = p) (hv : value p (c,z) = l)
    (hr : IsPrimitiveRoot l k) (hf : Branch p c z l F) (hg : Branch (p*k) c z 1 G) :
    (k : ℂ)^2 * deriv G 1 = -(l * deriv F l) := by
  have hr' : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) z) k := by
    change IsPrimitiveRoot (value p (c,z)) k
    rwa [hv]
  obtain ⟨x,m,g,d,hx,hg',hd,h0,hm,hu⟩ := satellite_coordinates hp hk hz hr'
  have hb : multiplier c p x 0 = l := by
    simpa only [multiplier, family, hx.value, add_zero, value] using hv
  have hi := capture_unfolding hf hb (parent_unfolds hp hz hx)
  have hj := capture_unfolding hg h0 hu
  refine inverse_ratio (inverse_derivative hf.analytic hg'.analytic hb hi)
    (inverse_derivative hg.analytic hd.analytic h0 hj) ?_
  rw [hm.deriv, mul_assoc, power_derivative hk hr hg'.analytic hb]
  ring

/-- Exact ratio of the two inverse multiplier derivatives at attachment. -/
theorem derivative_ratio (hp : 0 < p) (hk : 1 < k)
    (h : Extends p a F) (g : Extends (p*k) b G)
    (hr : IsPrimitiveRoot l k) (he : G 1 = F l) :
    (k : ℂ)^2 * deriv G 1 = -(l * deriv F l) := by
  obtain ⟨hl,hn⟩ := unit_root hk hr
  obtain ⟨z,hz,hf,hs⟩ := h.boundary l hl
  obtain ⟨w,hw,_,_⟩ := g.boundary 1 norm_one
  rw [he] at hw
  have hq := Nat.mul_pos hp (Nat.zero_lt_of_lt hk)
  have hm := align_landing hp hq hl norm_one hz hw
  obtain ⟨_,hg,_⟩ := landing_identification hq g.inside g.analytic norm_one hm
  rcases hs with ⟨hper,_⟩ | ⟨hl1,_⟩
  · exact branch_ratio hp hk hper hz.mult hr hf hg
  · exact (hn hl1).elim

theorem satellite_tangent (hp : 0 < p) (hk : 1 < k)
    (h : Extends p a F) (g : Extends (p*k) b G)
    (hr : IsPrimitiveRoot l k) (he : G 1 = F l) :
    TangentArcs p (p*k) a b (F l) k (arc F l) (arc G 1) := by
  obtain ⟨hl,hn⟩ := unit_root hk hr
  have hd : l ∈ closedDisk := by simp [closedDisk, hl]
  obtain ⟨ax,hx,dx⟩ := arc_derivative (h.analytic l hd)
  obtain ⟨ay,hy,dy⟩ := arc_derivative (g.analytic 1 (by simp [closedDisk]))
  have hv := velocity (regular_except_one h hd hn).1 (hr.ne_zero (Nat.zero_lt_of_lt hk).ne')
    (derivative_ratio hp hk h g hr he)
  rw [← dx, ← dy] at hv
  exact ⟨ax,ay,⟨hx,hy.trans he⟩,fun t => ⟨arc_boundary h hl t, arc_boundary g norm_one t⟩,
    ⟨hv.1,hv.2.1⟩,hv.2.2⟩

end LeanLibrary.SatelliteTangency
