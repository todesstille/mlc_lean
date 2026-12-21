module

public import LeanLibrary.ComplexDynamics.TunedRayOffsets.Orbit

/-! TunedRayOffsets — Offsets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayOffsets

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.SecondAccessCap

/-- The gap factor belongs to the parent. The two possible offsets
are separated by a factor of the full parent degree. -/
theorem offsets (h : P ≠ cusp) (g : Q ≠ cusp) (hm : 1 < m)
    (hq : Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) :
    ∃ b : Bool, ∀ u ∈ parameterAccess (P.tune Q).point,
    ∃ t ∈ Icc (frame h).a (frame h).b, direction t = u ∧
    ∃ r ∈ ({1,(2:ℝ)^P.time} : Set ℝ),
      (t-edge (frame h).a (frame h).b b)*(2^(P.time*m)-1) =
        (edge (frame h).a (frame h).b (!b)-edge (frame h).a (frame h).b b)*
          (2^P.time-1)*r := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  have hh := full_period g hm hq
  obtain ⟨b,hb⟩ := signs hm g hq
  refine ⟨b,?_⟩
  intro u hu
  obtain ⟨j,rfl⟩ := tuned_access (nonunit_tune h Q) hu
  obtain ⟨t,ht,he,hf⟩ := period_word h g j
  rw [hh] at hf
  have hz := solve k (fun i => bit g j i) (b := b) (fun i hi => hb j i (by omega))
    hf (opposite k g hq j)
  rw [Root.Frame.length] at hz
  refine ⟨t,ht,he,_,?_,hz⟩
  split <;> simp

end LeanLibrary.TunedRayOffsets
