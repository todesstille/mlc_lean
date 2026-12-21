module

public import LeanLibrary.ComplexDynamics.SecondAccessCap.Result

/-! Exact displacements of the two tuned accesses, including sign changes. -/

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

/-- Pulling a constant initial block off a word leaves just its last
two symbols. The scaling uses the full parent period. -/
theorem front (k : ℕ) (f : Fin (k+2) → Bool)
    (hf : ∀ i : Fin (k+2), i.val < k → f i = b) (t : ℝ) :
    (pullWord a d n f t - edge a d b)*((2:ℝ)^(n+1))^k =
    pullAngle a d n (f ⟨k,by omega⟩) (pullAngle a d n (f ⟨k+1,by omega⟩) t) - edge a d b := by
  induction k with
  | zero =>
    simp [pullWord,Fin.succ]
  | succ k ih =>
    let g (i : Fin (k+2)) := f i.succ
    have hg : ∀ i : Fin (k+2), i.val < k → g i = b :=
      fun i hi => hf i.succ (by simp;omega)
    have h₀ := hf 0 (by simp)
    rw [pullWord,h₀,pow_succ',← mul_assoc]
    have he (x : ℝ) : (pullAngle a d n b x - edge a d b)*2^(n+1) = x-edge a d b := by
      simp only [pullAngle,edge,add_sub_cancel_left]
      exact div_mul_cancel₀ _ (by positivity)
    rw [he]
    exact ih g hg

theorem solve (k : ℕ) (f : Fin (k+2) → Bool)
    (hf : ∀ i : Fin (k+2), i.val < k → f i = b)
    (ht : pullWord a d n f t = t)
    (he : f ⟨k,by omega⟩ ≠ f ⟨k+1,by omega⟩) :
    (t-edge a d b)*(2^((n+1)*(k+2))-1) =
      (edge a d (!b) - edge a d b)*(2^(n+1)-1)*
        (if f ⟨k,by omega⟩ = b then 1 else 2^(n+1)) := by
  have hh := front (a := a) (d := d) (n := n) k f hf t
  rw [ht] at hh
  rw [pow_mul,pow_add]
  have hp : (0:ℝ) < 2^(n+1) := by positivity
  simp only [pullAngle] at hh
  generalize (2:ℝ)^(n+1) = A at hp hh ⊢
  cases b <;> cases h₁ : f ⟨k,by omega⟩ <;> cases h₂ : f ⟨k+1,by omega⟩ <;>
    simp [h₁,h₂,edge] at he hh ⊢ <;>
    field_simp at hh <;> linarith

end LeanLibrary.TunedRayOffsets
