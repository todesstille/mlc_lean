module

public import LeanLibrary.ComplexDynamics.SecondPhaseCut.Anchor

/-! SecondPhaseCut — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseCut


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

open LeanLibrary.SecondPhaseBand

open LeanLibrary.DynamicalRays LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SecondAccessCap LeanLibrary.SharpSecondCap
open scoped ComplexConjugate
open LeanLibrary.Tuning.Root LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {x σ r ε : ℝ}


/-- Failure of a uniform bound forces passage through any prescribed
sufficiently remote vertical line, up to a choice of one of two sides.
The imaginary bound is independent even of the aperture. -/
theorem vertical :
    ∃ B > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C > (0:ℝ), ∃ N : ℕ,
    ∀ q ≥ N, ∀ m ≥ N, ∀ {P Q : Root}, P.point = plane q 0 → Q ≠ cusp →
    (Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) →
    ∀ {a d n}, WakeData a d n (P.tune Q).point →
    ∃ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ L > C, 168*(L+B) ≤ (m:ℝ) →
      168*(L+B) < (q:ℝ)^3 * (m:ℝ)^2 * diam (closedWake a d (P.tune Q).point) →
      ∃ r ∈ ({1,(2:ℝ)^q} : Set ℝ), ∃ t ∈ Ioo (0:ℝ) (ε*(r/2^(q*m))),
        let v := direction (x+σ*r*firstAngle (q*m))
        v ∈ parameterAccess (P.tune Q).point ∧
        ∃ z : ℂ, parameterRay v t = plane q (e/((m:ℂ)-z)) ∧
          (z.re = L ∨ z.re = -L) ∧ 0 < -(e.re*z.im) ∧ -(e.re*z.im) ≤ B := by
  obtain ⟨B,hB,K,hK⟩ := reach
  refine ⟨B,hB,?_⟩
  intro ε hε hε'
  obtain ⟨C,hC,N,hN⟩ := first_edge_exit ε hε hε'
  obtain ⟨A,hA,M,hM⟩ := anchor hε hε'
  refine ⟨C+A,by positivity,N+M+K,?_⟩
  intro q hq m hm P Q hp hg hq' a d n hw
  obtain ⟨x,hx,σ,hσ,e,he,hu⟩ := hN q (by omega) m (by omega) hp hg hq' hw
  refine ⟨x,hx,σ,hσ,e,he,?_⟩
  intro L hL hm' hd
  obtain ⟨r,hr,s,hs,hv,ht,hf⟩ := hu (84*(L+B)) (by linarith) (by linarith)
  let v := direction (x+σ*r*firstAngle (q*m))
  let t := ε*(r/2^(q*m))
  obtain ⟨ht',hh⟩ := hM q (by omega) m (by omega) _ hx _ hσ _ hr
  have hb (a : ℝ) (ha : a ∈ Icc s t) : scaled q m e (parameterRay v a) ≤ (m:ℝ)/2 := by
    refine le_trans ?_ (show 84*(L+B) ≤ (m:ℝ)/2 by linarith)
    rcases ha.1.eq_or_lt with rfl|ha'
    · exact ht.le
    exact (hf a ⟨ha',ha.2.trans ht'⟩).le
  have hx' := hh e he (hb t (right_mem_Icc.mpr hs.2.le))
  obtain ⟨b,hb',z,hz,hz'⟩ := hK q (by omega) m (by omega) _ he v (direction_norm _)
    s t hs.1 hs.2.le L (by linarith) (hx'.trans_lt (by linarith)) ht.ge hb
  exact ⟨r,hr,b,⟨hs.1.trans_le hb'.1,hb'.2⟩,hv,z,hz,hz'⟩

end LeanLibrary.SecondPhaseCut
