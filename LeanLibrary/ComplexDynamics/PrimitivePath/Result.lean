module

public import LeanLibrary.ComplexDynamics.PrimitivePath.Inverse
public import LeanLibrary.ComplexDynamics.PrimitivePath.Mirror
public import LeanLibrary.ComplexDynamics.PrimitivePath.Reverse
public import LeanLibrary.ComplexDynamics.PrimitivePath.Square
public import LeanLibrary.ComplexDynamics.PrimitivePath.Rate
public import LeanLibrary.ComplexDynamics.PrimitivePath.Parameter

public section
noncomputable section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

theorem primitive_entry {p : ℕ} {c x : ℂ} (hp : 0 < p)
    (hm : minimalPeriod (quadraticMap c) x = p) (hd : deriv ((quadraticMap c)^[p]) x = 1) :
    RadialEntry p 1 c x := by
  obtain ⟨g,b,k,j,hf,hk,h0,he,hj,_⟩ := primitive_splitting hp hm hd
  obtain ⟨hb,ha⟩ := mirror_derivative hk h0 hj (coordinate_product hk)
  obtain ⟨ht,hi⟩ := negative_enters hb ha
  have hh := mirror_parameter he ht (mirror_coordinate hk h0)
  have hr := radial_return hp (by decide : 0 < 1) (show IsPrimitiveRoot (1:ℂ) 1 from
    IsPrimitiveRoot.one) hf
  rw [Nat.mul_one] at hr
  exact ⟨_,_,hr,mirror_locus hp (branch_parametrizes hf) ht hi hh⟩

end LeanLibrary.PrimitivePath
