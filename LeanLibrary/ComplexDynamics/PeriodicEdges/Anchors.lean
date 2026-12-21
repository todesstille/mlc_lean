module

public import LeanLibrary.ComplexDynamics.ExteriorCone.Result

/-! Both characteristic edges down to the second dyadic scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicEdges

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
open LeanLibrary.DyadicOrientation LeanLibrary.ExteriorCone LeanLibrary.RayWindow
open LeanLibrary.UnitFractionOrbit LeanLibrary.LeftRay LeanLibrary.MeridianArc
open LeanLibrary.CriticalShot LeanLibrary.CompanionTip
open LeanLibrary.OuterBridge LeanLibrary.QuadraticShot
variable {n q : ℕ} {a s t δ x y B C : ℝ} {c : ℂ}

/-- Each reference point is itself in the Mandelbrot set. -/
theorem anchors :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ z : ℂ, ‖z‖ ≤ B ∧
      plane n z ∈ mandelbrotSet ∧ ∀ t : ℝ, 0 < t → t ≤ height n →
        (n:ℝ)^3 * dist (parameterRay (direction (1/2^(n+1))) t) (plane n z) ≤ 84*B := by
  obtain ⟨B,hB,c,_,C,_,hh⟩ := first_link
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨K,P,w,E,hp,_,hw,_,_,hm,_,_,_,_,_,ht,_,_,_,hd⟩ := hn
  have he : direction (1/2^(n+1)) = DyadicOrientation.firstDirection n := by
    unfold direction DyadicOrientation.firstDirection
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  refine ⟨P w,hp.small w hw,hm.1,fun t ht' hu => ?_⟩
  rw [he]
  exact hd _ (ht (Or.inr ⟨t,⟨ht',hu⟩,rfl⟩)) _ (ht (Or.inl rfl))

theorem rotate (x y : ℝ) :
    direction x * Complex.exp (-((2*Real.pi*(y-x):ℝ):ℂ)*I) = direction y := by
  unfold direction
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem approach : Tendsto height atTop (nhds 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem propagate (ha : 1 ≤ a) (ht : 0 < t) (hs : a*t ≤ 1) (hc : c ∈ mandelbrotSet)
    (hy : t^2 + (2*Real.pi*(y-x))^2 ≤ a*t^2) :
    dist (parameterRay (direction y) t) c ≤
      ExteriorCone.factor a ^ 2 * dist (parameterRay (direction x) t) c := by
  simpa only [rotate] using ExteriorCone.bound (direction_norm x) ha ht hs hc hy

end LeanLibrary.PeriodicEdges
