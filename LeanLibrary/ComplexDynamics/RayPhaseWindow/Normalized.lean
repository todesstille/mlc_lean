module

public import LeanLibrary.ComplexDynamics.RayPhaseWindow.Index

/-! RayPhaseWindow — Normalized. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayPhaseWindow

open Function Set Filter Metric Topology Complex
open LeanLibrary.FlightClock LeanLibrary.OuterBridge LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MeridianArc
variable {n l m q N k J : ℕ} {a D A h H t : ℝ} {w e s : ℂ}

/-- The window half-width l is chosen after all constants and the
period. There is no requirement on the ratio m/q. -/
def Window (q m l : ℕ) :=
  Icc (((2:ℝ)^(q*(m+l)))⁻¹) (((2:ℝ)^(q*(m-l)))⁻¹)

theorem normalized (hq : 0 < q) (hD : 0 ≤ D)
    (hA : ((2:ℝ)^(q*J))⁻¹ ≤ A) (ha : A ≤ 1) (hw : Tracks q N D w e A)
    (hm : J+l ≤ m) (ht : t ∈ Window q m l) :
    ∃ z : ℂ, ‖z‖ ≤ 3*D + J + l + 1 + N ∧ parameterRay w t = plane q (e / ((m:ℂ)-z)) := by
  rw [pow_mul] at hA
  rw [Window,pow_mul,pow_mul] at ht
  obtain ⟨r,h₁,h₂,b,hb,hb'⟩ := choose (one_lt_pow₀ (by norm_num) hq.ne') hm hA ha ht.1 ht.2
  obtain ⟨s,hs,hs'⟩ := hw r b hb
  refine ⟨_,shift hD hs h₁ h₂ N,?_⟩
  rw [hb',← pow_mul,Nat.mul_comm q,hs']
  congr 2
  ring

theorem uniform :
    ∃ J : ℕ, ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop,
    ∀ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
    ∀ l m : ℕ, J+l ≤ m → ∀ t ∈ Window q m l,
      ∃ z : ℂ, ‖z‖ ≤ B+l ∧ parameterRay (direction b) t = plane q (e / ((m:ℂ)-z)) := by
  obtain ⟨j,N,_,_,hp⟩ := FlightClock.primary
  let J := 2*j+2*N+4
  refine ⟨J,3*(j:ℝ)+J+1+N,by positivity,?_⟩
  filter_upwards [hp,eventually_gt_atTop 0] with q hq hq' b hb
  obtain ⟨e,he,A,hA,ha,hw⟩ := hq _ hb
  refine ⟨e,he,?_⟩
  intro l m hm t ht
  obtain ⟨z,hz,hz'⟩ := normalized hq' (by positivity) hA ha hw hm ht
  exact ⟨z,hz.trans_eq (by ring),hz'⟩

end LeanLibrary.RayPhaseWindow
