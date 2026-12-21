module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem coordinate_of_regular {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) (hd : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, Coordinate f a g := by
  -- BEGIN PROOF
  let g := HasStrictDerivAt.localInverse f (deriv f a) a ha.hasStrictDerivAt hd
  have hleft : ∀ᶠ t in 𝓝 a, g (f t) = t := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hright : ∀ᶠ y in 𝓝 (f a), f (g y) = y := ha.hasStrictDerivAt.eventually_right_inverse hd
  have hLin : LeftInvOn g f {t | g (f t) = t} := fun _ ht ↦ ht
  have hRin : LeftInvOn f g {y | f (g y) = y} := fun _ hy ↦ hy
  exact ⟨g, ha, hd, ha.analyticAt_localInverse hd, hleft, hright,
    ⟨_, hleft, hLin.injOn⟩, ⟨_, hright, hRin.injOn⟩⟩
  -- END PROOF

end LeanLibrary.MultiplierRegularity
