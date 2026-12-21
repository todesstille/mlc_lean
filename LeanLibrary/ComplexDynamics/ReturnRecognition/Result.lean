module

public import LeanLibrary.ComplexDynamics.ReturnRecognition.Boundary

/-! Recognition of a satellite chart from a log disk and a denominator-squared jet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnRecognition

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- The parent may use any analytic parametrization P in the original
rotation plane. The new block needs only its center and derivative here. -/
theorem recognize {R : ℝ} (hp : 0 < p) (hq : 1 < q) (e : Extends p a H)
    (e' : Extends (p*q) a₀ J) (hr : IsPrimitiveRoot (turn u) q) (he : J 1 = H (turn u))
    (hP : AnalyticOnNhd ℂ P (ball 0 R)) (hu : u ∈ ball (0:ℂ) R) (hi : u.im = 0)
    (hh : EqOn (param ∘ P) (H ∘ turn) (upper R))
    (hf : f 0 = u) (hd : HasDerivAt f (((q:ℂ)^2)⁻¹) 0)
    (d : Model F Ω r (P ∘ f)) :
    EqOn (param ∘ gamma F r (P ∘ f)) (J ∘ turn) (upper (targetR r)) := by
  obtain ⟨hb,hj⟩ := boundary_data e hP hu hi hh
  have hn := satellite_regular hp hq e e' hr he
  apply identify e' d.log_disk _ _ hn
  · rw [d.jet.1,comp_apply,hf,hb,he]
  have hr' := derivative_ratio hp hq e e' hr he
  have hχ := inverse_data d.inverse
  have hD : HasDerivAt (f ∘ chi F r) (((q:ℂ)^2)⁻¹ * (-1)) 0 := by
    exact (show HasDerivAt f (((q:ℂ)^2)⁻¹) (chi F r 0) by rw [hχ.2.2.1];exact hd).comp 0 hχ.2.2.2
  have h₀ : (f ∘ chi F r) 0 = u := by rw [comp_apply,hχ.2.2.1,hf]
  rw [← h₀] at hj
  change deriv ((param ∘ P) ∘ (f ∘ chi F r)) 0 = _
  rw [(hj.comp 0 hD).deriv,h₀]
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linear_combination -kappa * hr'

end LeanLibrary.ReturnRecognition
