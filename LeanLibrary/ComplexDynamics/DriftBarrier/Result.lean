module

public import LeanLibrary.ComplexDynamics.DriftBarrier.Error
public import LeanLibrary.ComplexDynamics.DriftBarrier.Real
public import LeanLibrary.ComplexDynamics.DriftBarrier.Norm
public import LeanLibrary.ComplexDynamics.DriftBarrier.Large
public import LeanLibrary.ComplexDynamics.DriftBarrier.Small
public import LeanLibrary.ComplexDynamics.DriftBarrier.Zero

public section
noncomputable section

namespace LeanLibrary.DriftBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift

variable {q : ℕ} {K t : ℝ} {W V : ℂ}

theorem barrier_image (hq : 0 < q) (h : Drifts q t W V) (ht : 0 < t)
    (ha : (q:ℝ)^2*t ≤ 1) (hk : 0 ≤ K) (hw : W.re ≤ K) (hb : t*‖W‖ ≤ 4) :
    V.re < K ∧ t*‖V‖ < 4 :=
  ⟨decrease_real hq ht.le ha hk hw (drift_small h hb),
    decrease_norm hq ht ha hb (drift_small h hb)⟩

theorem fixed_outside (hq : 0 < q) (h : Drifts q t W W) (ht : 0 < t)
    (ha : (q:ℝ)^2*t ≤ 1) : W.re < 0 ∧ t*‖W‖ < 4 := by
  have hb := fixed_small hq (fixed_modulus h ht.le)
  refine ⟨?_,hb⟩
  by_contra! hw
  exact (barrier_image hq h ht ha hw le_rfl hb.le).1.false

end LeanLibrary.DriftBarrier
