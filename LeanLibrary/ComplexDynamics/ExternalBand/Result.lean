module

public import LeanLibrary.ComplexDynamics.ExternalBand.Family

/-! ExternalBand — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalBand

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

variable {F G Ψ P : ℂ → ℂ → ℂ} {A : Set ℂ} {h b : ℝ}

/-- The real fundamental segment includes both ends. -/
def segment (h b : ℝ) : Set ℂ := Complex.ofReal '' Icc h (b*h)

theorem compact (h b : ℝ) : IsCompact (segment h b) :=
  isCompact_Icc.image continuous_ofReal

theorem overlap (hb : 1 < b) {z : ℂ} (hz : z ∈ segment h b)
    (hw : (b:ℂ)*z ∈ segment h b) : z = h := by
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨u,hu,he⟩ := hw
  rw [← ofReal_mul,ofReal_inj] at he
  subst u
  rw [le_antisymm (le_of_mul_le_mul_left hu.2 (by linarith : 0 < b)) ht.1]

/-- The two endpoint germs are sufficient on the compact band.
Thickening then gives a genuine open overlap. -/
theorem of_segment (hb : 1 < b)
    (hr : ∀ p ∈ A, ∀ t ∈ Icc h (b*h), ∀ᶠ r : ℂ × ℂ in 𝓝 (p,(t:ℂ)),
      ContinuousAt (uncurry Ψ) r ∧ AnalyticAt ℂ (Ψ r.1) r.2 ∧
        AnalyticAt ℂ (fun u => Ψ u r.2) r.1)
    (he : ∀ p ∈ A, ∀ᶠ r : ℂ × ℂ in 𝓝 (p,(h:ℂ)),
      F r.1 (Ψ r.1 r.2) = Ψ r.1 (b*r.2)) :
    Family F b A (segment h b) Ψ := by
  constructor
  · rintro p hp _ ⟨t,ht,rfl⟩
    exact hr p hp t ht
  intro p hp z hz hw
  rw [overlap hb hz hw]
  exact he p hp

/-- Composition with the projection to the cylinder. Equivariance
is needed only at overlap points, in particular only at the lower end
for a single fundamental segment. -/
theorem Family.project (h₀ : Family F L A S Ψ)
    (hp : ∀ p ∈ A, ∀ z ∈ S, AnalyticAt ℂ (uncurry P) (p,Ψ p z))
    (he : ∀ p ∈ A, ∀ z ∈ S, L*z ∈ S → ∀ᶠ r : ℂ × ℂ in 𝓝 (p,z),
      G r.1 (P r.1 (Ψ r.1 r.2)) = P r.1 (F r.1 (Ψ r.1 r.2))) :
    Family G L A S (fun p z => P p (Ψ p z)) := by
  constructor
  · intro p h₁ z h₂
    have hc := (h₀.regular p h₁ z h₂).self_of_nhds.1
    have ht : Tendsto (fun r : ℂ × ℂ => (r.1,Ψ r.1 r.2)) (𝓝 (p,z)) (𝓝 (p,Ψ p z)) :=
      (continuousAt_fst.prodMk_nhds hc)
    filter_upwards [h₀.regular p h₁ z h₂,ht.eventually
      (hp p h₁ z h₂).eventually_analyticAt] with r hr hP
    obtain ⟨h₃,h₄,h₅⟩ := hr
    refine ⟨hP.continuousAt.comp (f := fun q : ℂ × ℂ => (q.1,Ψ q.1 q.2))
      (continuousAt_fst.prodMk_nhds h₃),?_,?_⟩
    · exact hP.comp (f := fun w => (r.1,Ψ r.1 w)) (analyticAt_const.prod h₄)
    exact hP.comp (f := fun u => (u,Ψ u r.2)) (analyticAt_id.prod h₅)
  intro p h₁ z h₂ hw
  filter_upwards [h₀.law p h₁ z h₂ hw,he p h₁ z h₂ hw] with r hr hP
  exact hP.trans (congrArg (P r.1) hr)

end LeanLibrary.ExternalBand
