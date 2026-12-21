module

public import LeanLibrary.ComplexDynamics.RadialBranch.Branch
public import LeanLibrary.ComplexDynamics.RadialBranch.Start
public import LeanLibrary.ComplexDynamics.RadialBranch.Path
public import LeanLibrary.ComplexDynamics.RadialBranch.Repeat
public import LeanLibrary.ComplexDynamics.RadialBranch.Transport
public import LeanLibrary.ComplexDynamics.RadialBranch.Crossing
public import LeanLibrary.ComplexDynamics.RadialBranch.Use

public section
noncomputable section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

theorem radial_return {p q : ℕ} {c x l : ℂ} {g b : ℂ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (hr : IsPrimitiveRoot l q)
    (h : Parametrizes c x p l g b) :
    MovingReturn (p*q) q c x (radialParameter c l g) (radialMark l b) := by
  obtain ⟨ha,he,_⟩ := radius_germ l
  obtain ⟨h0,h1,h2,h3⟩ := radial_data h ha he
  refine ⟨Nat.mul_pos hp hq,hq,h0,h1,h2,h3,?_⟩
  filter_upwards [radius_realizes h ha he] with t ht
  exact repeat_mark hp hr ht.1 ht.2

end LeanLibrary.RadialBranch
