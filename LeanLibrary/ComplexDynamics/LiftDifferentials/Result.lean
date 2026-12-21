module

public import LeanLibrary.ComplexDynamics.LiftDifferentials.Transfer
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! LiftDifferentials — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDifferentials

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.SatellitePlanes
variable {e c : ℂ} {i j b₀ n : ℕ} {P : Plane}

theorem lift_weak (hv : Linear g y b U V) (hu : Linear f x a u v)
    (hy : Φ x = y) (hh : PlaneQC Φ) (ht : TraceOn S Φ) (hs : IsCompact S)
    (he : Φ '' S = K) (hk : ∀ w, g w ∈ K ↔ w ∈ K)
    (hm : Complex.exp M = b)
    (hd : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L) :
    ∃ E, HasWeakFDerivOn volume ⊤ (⇑A) E ∧
      ∀ᵐ z : ℂ, z ∈ stays M V K → bar E z = 0 := by
  have hh' := inverse_trace hh ht hs
  rw [he] at hh'
  have h₁ : ∀ w : ℂ, QCOn {w} Φ.symm :=
    fun w => (hh.local_bounds (isCompact_singleton (x:=w)).isBounded).2
  have hc : IsCompact K := he ▸ hs.image Φ.continuous
  exact global_weak (local_lift hv hu (by rw [← hy,Φ.symm_apply_apply]) Φ.symm.continuous
    (chart_local h₁ hh' hc) hk hm hd.forward hd.first)

/-- Every logarithm of the actual straightened repelling multiplier
uses this same lifted map. The antiholomorphic contribution vanishes
on all classes which stay in the model filled set. -/
theorem marked (h : StraightenedOrbits.Chart P i b₀ c e Φ)
    (hc : c ∈ P.X i n) (hi : i < b₀) (hb : b₀ ≤ j) (hj : j < n) :
    ∃ (u v U V : ℂ → ℂ) (d : ℂ) (A : ℂ ≃ₜ ℂ) (E : ℂ → ℂ →L[ℝ] ℂ),
      Linear ((quadraticMap c)^[period P i j]) (tip P i j c) (P.mark i j c) u v ∧
      Linear ((quadraticMap e)^[period P b₀ j]) (tip P b₀ j e) (P.mark b₀ j e) U V ∧
      HasWeakFDerivOn volume ⊤ (⇑A) E ∧
      ∀ M : ℂ, Complex.exp M = P.mark b₀ j e →
        Complex.exp (M+d) = P.mark i j c ∧
        Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M (M+d) ∧
        (∀ᵐ z : ℂ, z ∈ stays M V (filled e) → bar E z = 0) ∧
        (∫ z in PeriodTiles.tile M, bar E z) = (Real.pi:ℂ)*d := by
  have hp := h.repelling_pair hc hi hb hj
  obtain ⟨u,v,U,V,hu,hv⟩ := both hp
  obtain ⟨d,A,_,ha⟩ := logarithmic (regular_charts hp hu hv)
  have he := (Realizes.topological h).filled_image
  have hh (M : ℂ) (hm : Complex.exp M = P.mark b₀ j e) :=
    lift_weak hv hu hp.match_pt hp.qc (Realizes.hybrid h).trace
      (Realizes.compact h) he (fun w => filled_iter_iff e w _) hm (ha M hm).2
  have hn := norm_pos_iff.mp (zero_lt_one.trans hp.repelling')
  obtain ⟨E,hE,_⟩ := hh _ (Complex.exp_log hn)
  refine ⟨u,v,U,V,d,A,E,hu,hv,hE,fun M hm => ⟨(ha M hm).1,(ha M hm).2,?_,?_⟩⟩
  · obtain ⟨D,hD,hk⟩ := hh M hm
    have hu' := hE.ae_eq hD
    rw [Opens.coe_top,Measure.restrict_univ] at hu'
    filter_upwards [hu',hk] with z hz hz' hs
    rw [bar,hz]
    exact hz' hs
  · simpa only [add_sub_cancel_left] using
      (exact_mean (log_positive hm hp.repelling') (ha M hm).2.forward hE).2

end LeanLibrary.LiftDifferentials
