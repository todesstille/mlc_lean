module

public import LeanLibrary.ComplexDynamics.SecondCrossingStrip.Deep

/-! SecondCrossingStrip — Strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondCrossingStrip

open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap LeanLibrary.TunedParentChoice
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SecondPhaseBand
open LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SharpSecondCap LeanLibrary.DynamicalRays
open scoped ComplexConjugate
open LeanLibrary.Tuning.Root LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {q m n p A : ℕ} {u w v z e : ℂ} {B C H ε x σ r t : ℝ}

/-- If the scaled diameter is large, a *single* tuned ray has a
continuous lift crossing the whole interval of phases. Every height
on the remote part of this lift is below the local scale by A extra
periods, where A is prescribed before any thresholds. -/
theorem strip :
    ∃ B > (0:ℝ), ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C > (0:ℝ), ∃ N : ℕ,
    ∀ q ≥ N, ∀ m ≥ N, ∀ {P Q : Root}, P.point = plane q 0 → Q ≠ cusp →
    (Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) →
    ∀ {a d n}, WakeData a d n (P.tune Q).point →
    ∃ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ H ≥ C, 168*(H+B) ≤ (m:ℝ) →
      168*(H+B) < (q:ℝ)^3 * (m:ℝ)^2 * diam (closedWake a d (P.tune Q).point) →
      ∃ r ∈ ({1,(2:ℝ)^q} : Set ℝ),
        let v := direction (x+σ*r*firstAngle (q*m))
        let t := ε*(r/2^(q*m))
        v ∈ parameterAccess (P.tune Q).point ∧
        ∃ s ∈ Ioo (0:ℝ) t, ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
        ∃ f : ℝ → ℂ, ContinuousOn f (Icc s t) ∧
          (∀ a ∈ Icc s t, parameterRay v a = point q m e (f a) ∧
            0 < -(e.re*(f a).im) ∧ -(e.re*(f a).im) ≤ B) ∧
          (∀ a ∈ Ico s t, Deep q m A C a (f a)) ∧
          ∀ y ∈ Icc C H, ∃ a ∈ Ico s t, (f a).re = b*y := by
  obtain ⟨B,hB,K,hK⟩ := traverse
  refine ⟨B,hB,?_⟩
  intro A ε hε hε'
  obtain ⟨C,hC,N,hN⟩ := first_edge_exit ε hε hε'
  obtain ⟨D,hD,M,hM⟩ := SecondPhaseCut.anchor hε hε'
  obtain ⟨F,hF,J,hJ⟩ := deep B A
  refine ⟨C+D+F,by positivity,N+M+K+J,?_⟩
  intro q hq m hm P Q hp hg hq' a d n hw
  obtain ⟨x,hx,σ,hσ,e,he,hu⟩ := hN q (by omega) m (by omega) hp hg hq' hw
  refine ⟨x,hx,σ,hσ,e,he,?_⟩
  intro H hH hm' hd
  obtain ⟨r,hr,s,hs,hv,ht,hf⟩ := hu (84*(H+B)) (by linarith) (by linarith)
  let v := direction (x+σ*r*firstAngle (q*m))
  let t := ε*(r/2^(q*m))
  obtain ⟨ht',hh⟩ := hM q (by omega) m (by omega) _ hx _ hσ _ hr
  have hb (a : ℝ) (ha : a ∈ Icc s t) : scaled q m e (parameterRay v a) ≤ (m:ℝ)/2 := by
    refine le_trans ?_ (show 84*(H+B) ≤ (m:ℝ)/2 by linarith)
    rcases ha.1.eq_or_lt with rfl|ha'
    · exact ht.le
    exact (hf a ⟨ha',ha.2.trans ht'⟩).le
  have hx' := hh e he (hb t (right_mem_Icc.mpr hs.2.le))
  have htop : scaled q m e (parameterRay v (top q m)) ≤ m :=
    (hf _ ⟨hs.2.trans_le ht',le_rfl⟩).le.trans (by linarith)
  obtain ⟨b,hb',f,hc,hz,hi⟩ := hK q (by omega) m (by omega) _ he v (direction_norm _)
    s t hs.1 hs.2.le _ H (by positivity) hH (hx'.trans_lt (by linarith)) ht.ge hb
  refine ⟨r,hr,hv,s,hs,b,hb',f,hc,hz,?_,hi⟩
  intro a ha p hd' hp' hh'
  obtain ⟨hy,h₁,h₂⟩ := hz a ⟨ha.1,ha.2.le⟩
  exact hJ q (by omega) m (by omega) _ hx _ hσ _ hr _ he htop ε hε' a
    (hs.1.trans_le ha.1) ha.2 _ hy h₁ h₂ p (by linarith) hp' hh'

end LeanLibrary.SecondCrossingStrip
