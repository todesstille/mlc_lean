module

public import LeanLibrary.ComplexDynamics.TunedRayProximity.Prefix

/-! TunedRayProximity — Mirror. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayProximity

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

theorem real_parameter (ht : 0 < t) : (parameterRay 1 t).im = 0 := by
  obtain ⟨hp,he⟩ := critical_on_ray norm_one ht
  have hh := (LeftRay.right hp).2
  rw [he] at hh
  nlinarith

theorem inverse_reflect {z : ℂ} (hz : z ∈ half) :
    conj (mandelPoint (cexp (-conj z))) = mandelPoint (cexp (-z)) := by
  apply AccessSide.reflection (F := fun u => mandelPoint (cexp (-u))) _ _ hz
  · intro w hw
    have hh : cexp (-w) ∈ DiskRadical.puncturedBall := by
      refine ⟨?_,Complex.exp_ne_zero _⟩
      rw [DiskRadical.unitBall,mem_ball_zero_iff]
      rwa [Complex.norm_exp,Real.exp_lt_one_iff,neg_re,neg_neg_iff_pos]
    exact (mandel_regular hh).1.comp (f := fun u => cexp (-u)) (by fun_prop)
  intro x hx
  simpa [parameterRay,radiusPoint] using real_parameter hx

theorem ray_reflect (hu : ‖u‖ = 1) (ht : 0 < t) :
    parameterRay (conj u) t = conj (parameterRay u t) := by
  obtain ⟨a,_,rfl⟩ := normalized_direction hu
  let z := (t:ℂ)+a*(2*Real.pi*I)
  have hz : z ∈ half := by
    change 0 < z.re
    simpa [z] using ht
  have he : cexp (-z) = radiusPoint (direction a) t := by
    rw [show -z = -(a:ℂ)*(2*Real.pi*I)+ -t by unfold z;ring,Complex.exp_add]
    simp [radiusPoint,direction]
  have hf : cexp (-conj z) = radiusPoint (conj (direction a)) t := by
    rw [← map_neg,Complex.exp_conj,he]
    simp only [radiusPoint,map_mul,conj_ofReal]
  have hh := inverse_reflect hz
  rw [hf,he] at hh
  rw [parameterRay,parameterRay,← hh,conj_conj]

theorem access_reflect {c : ℂ} (hu : u ∈ parameterAccess c) :
    conj u ∈ parameterAccess (conj c) := by
  obtain ⟨hl,k,hk,hn,he⟩ := hu
  refine ⟨?_,k,hk,by rw [norm_conj,hn],?_⟩
  · apply (continuous_conj.continuousAt.tendsto.comp hl).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ray_reflect hn ht).symm
  simpa [squareIter] using congrArg conj he

theorem conj_bit (hu : ‖u‖ = 1) (hv : u ≠ 1) (hb : circleBit u = false) :
    circleBit (conj u) = true := by
  obtain ⟨a,ha,rfl⟩ := normalized_direction hu
  have h₀ : 0 < a := ha.1.lt_of_ne (by rintro rfl; simp [direction] at hv)
  have he : conj (direction a) = direction (1-a) := by
    rw [direction,direction,← Complex.exp_conj]
    rw [show -((↑(1-a):ℂ))*(2*Real.pi*I) =
      conj (-(a:ℂ)*(2*Real.pi*I)) + -(2*Real.pi*I) by simp [map_ofNat];ring]
    rw [Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]
  rw [bit_value ha,decide_eq_false_iff_not] at hb
  rw [he,bit_value ⟨by linarith [ha.2],by linarith⟩]
  exact decide_eq_true (by linarith)

end LeanLibrary.TunedRayProximity
