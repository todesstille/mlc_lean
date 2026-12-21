module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Paste
public import LeanLibrary.ComplexDynamics.HybridRigidity.Rickman

/-! Polynomial rigidity on a connected filled set (Douady–Hubbard, I, Corollary 2). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open MeasureTheory TopologicalSpace TauCeti Bornology Asymptotics
variable {P Q : ℂ[X]} {H G : ℂ → ℂ} {d : ℕ}

/-- Only local Sobolev regularity and the Cauchy–Riemann equations on the
filled set are needed in addition to the topological germ. -/
def HybridGerm (P Q : ℂ[X]) (H : ℂ → ℂ) : Prop :=
  ∃ (V : Opens ℂ) (D : ℂ → ℂ →L[ℝ] ℂ), Germ P Q V H ∧
    HasWeakFDerivOn volume V H D ∧ MemLp D 2 (volume.restrict (V : Set ℂ)) ∧
    ∀ᵐ z ∂volume.restrict P.filledJuliaSet, D z 1 + I * D z I = 0

theorem Replacement.affine (hr : Replacement P Q H G) (hg : Differentiable ℂ G) :
    ∃ a b : ℂ, P.IsLinearConjugacy Q a b ∧ EqOn (fun z => a*z+b) H P.filledJuliaSet := by
  obtain ⟨c,hc,hl⟩ := hr.slope
  have ho : G =o[cobounded ℂ] (fun z => z^2) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · exact (eventually_ne_cobounded (0:ℂ)).mono fun z hz h => (pow_ne_zero 2 hz h).elim
    · have hh := hl.mul (tendsto_inv₀_cobounded (α:=ℂ))
      rw [mul_zero] at hh
      exact hh.congr' (.of_forall fun z => by simp only [div_eq_mul_inv]; ring)
  have he (z) : G z = deriv G 0 * z + G 0 := (hg.eq_affine_of_isLittleO_sq ho z).trans (add_comm _ _)
  have hn : deriv G 0 ≠ 0 := by
    intro h
    have hz : Tendsto (fun z => G z / z) (cobounded ℂ) (𝓝 0) := by
      have hh := (tendsto_inv₀_cobounded (α:=ℂ)).const_mul (G 0)
      rw [mul_zero] at hh
      exact hh.congr' (.of_forall fun z => by dsimp only; rw [he z,h,zero_mul,zero_add,div_eq_mul_inv])
    exact hc (tendsto_nhds_unique hl hz)
  refine ⟨deriv G 0,G 0,⟨isUnit_iff_ne_zero.mpr hn, Polynomial.funext fun z => ?_⟩,?_⟩
  · simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X]
    exact (he _).symm.trans ((hr.conjugates z).trans (congrArg (fun w => Q.eval w) (he z)))
  · exact fun z hz => (he z).symm.trans (hr.eq hz)

theorem hybrid_rigidity (hd : 2 ≤ d) (hp : P.natDegree = d) (hq : Q.natDegree = d)
    (hP : IsConnected P.filledJuliaSet) (hQ : IsConnected Q.filledJuliaSet)
    (g : HybridGerm P Q H) :
    ∃ a b : ℂ, P.IsLinearConjugacy Q a b ∧ EqOn (fun z => a*z+b) H P.filledJuliaSet := by
  obtain ⟨V,D,ht,hw,hl,hc⟩ := g
  obtain ⟨G,hr⟩ := replace_exterior ht hd hp hq hP hQ
  exact hr.affine (rickman (isCompact_filledJuliaSet (hp ▸ hd : 2 ≤ P.natDegree))
    ht.contains ht.continuous hw hl hc hr.continuous hr.eq hr.external hr.inj)

theorem quadratic_affine {c c' a b : ℂ}
    (h : (quadraticPoly c).IsLinearConjugacy (quadraticPoly c') a b) :
    c = c' ∧ a = 1 ∧ b = 0 := by
  have h₀ := h.eval_eq 0
  have h₁ := h.eval_eq 1
  have h₂ := h.eval_eq (-1)
  simp only [eval_quadraticPoly,quadraticMap] at h₀ h₁ h₂
  have hb : a*b = 0 := by linear_combination (h₂ - h₁)/4
  have ha : a*(a-1) = 0 := by linear_combination h₀ - (h₁ + h₂)/2
  have eb := (mul_eq_zero.mp hb).resolve_left h.1.ne_zero
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h.1.ne_zero)
  exact ⟨by simpa only [ea,eb,zero_pow (by decide : 2 ≠ 0),zero_add,one_mul,add_zero] using h₀,ea,eb⟩

theorem quadratic_rigidity {c c' : ℂ}
    (hp : IsConnected (quadraticPoly c).filledJuliaSet)
    (hq : IsConnected (quadraticPoly c').filledJuliaSet)
    (g : HybridGerm (quadraticPoly c) (quadraticPoly c') H) :
    c = c' ∧ EqOn id H (quadraticPoly c).filledJuliaSet := by
  obtain ⟨a,b,h,he⟩ := hybrid_rigidity le_rfl (natDegree_quadraticPoly c)
    (natDegree_quadraticPoly c') hp hq g
  obtain ⟨hc,rfl,rfl⟩ := quadratic_affine h
  exact ⟨hc,by simpa [Function.id_def] using he⟩

end LeanLibrary.HybridRigidity
