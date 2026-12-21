module

public import LeanLibrary.ComplexDynamics.RepellingPath.Point
public import LeanLibrary.ComplexDynamics.RepellingPath.Unify
public import LeanLibrary.ComplexDynamics.RepellingPath.Petals
public import LeanLibrary.ComplexDynamics.RepellingPath.Outside
public import LeanLibrary.ComplexDynamics.RepellingPath.Tends
public import LeanLibrary.ComplexDynamics.RepellingPath.Values

public section
noncomputable section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

theorem repelling_approach {n : ℕ} {c x : ℂ} (h : Parabolic n c) (hf : UnitTime c x n) :
    ∃ (q : ℕ) (P Z : ℂ → ℂ), RepellingApproach n q c x P Z := by
  obtain ⟨p,q,hp,hq,rfl,hm,hr⟩ := formal_at_point h hf
  obtain ⟨P,Z,hs,he⟩ := entry_by_order hp hq hm hr
  exact ⟨q,P,Z,hs,return_order hp hq hm hr,he⟩

theorem expanding_parameters {n q : ℕ} {c x : ℂ} {P Z : ℂ → ℂ}
    (h : RepellingApproach n q c x P Z) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ interior mandelbrotSet ∧
      (quadraticMap (P t))^[n] (Z t) = Z t ∧
      1 < ‖deriv ((quadraticMap (P t))^[n]) (Z t)‖ := by
  filter_upwards [real_path_values h,self_mem_nhdsWithin] with t ht ht'
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [ht.2.2]
  exact radial_expands h.order ht'

end LeanLibrary.RepellingPath
