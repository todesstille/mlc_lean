module

public import LeanLibrary.ComplexDynamics.PhysicalLiftSupport.Model

/-! PhysicalLiftSupport — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalLiftSupport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.KoenigsGerms
open LeanLibrary.StraightenedOrbits LeanLibrary.OrientedGerms LeanLibrary.MultiplierRegularity
open LeanLibrary.Surgery LeanLibrary.HybridRigidity
variable {a b x y z M L : ℂ} {f g u v U V H F h : ℂ → ℂ} {Φ A : ℂ ≃ₜ ℂ}
variable {K S : Set ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

open LeanLibrary.LiftDifferentials LeanLibrary.PeriodTiles LeanLibrary.PeriodIntegrals
open LeanLibrary.ExteriorSheets LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.SatellitePlanes LeanLibrary.ExternalSeries

open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.ExternalUniformization
variable {e β : ℂ} {p : ℕ} {G : ℂ → ℂ}
local notation "𝓕" => Family e p M V G

/-- The excluded model seams need not be marked individually. -/
theorem support (hg : ExteriorChart e G) (hb : Lands G 1 β) (hc : e ∈ filled e)
    (hy : y ∈ filled e) (hne : y ≠ β) (hp : 0 < p)
    (hv : Linear ((quadraticMap e)^[p]) y b U V) (hu : Linear f x a u v)
    (hx : Φ x = y) (hh : PlaneQC Φ) (ht : TraceOn S Φ) (hs : IsCompact S)
    (he : Φ '' S = filled e) (hm : Complex.exp M = b) (hl : Complex.exp L = a)
    (hd : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L) :
    ∃ E, HasWeakFDerivOn volume ⊤ (⇑A.symm) E ∧
      Supported L (fun d : 𝓕 => A '' domain d) (bar E) := by
  let J := {z : ℂ | ¬ ∃ (d : 𝓕) (k : ℤ × ℤ), z + shift M k ∈ domain d}
  have hj : volume (J \ stays M V (filled e)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ExteriorSheets.cover hg hb hc hy hne hp hv hm))
    exact fun _ hz h => hz.1 (h hz.2)
  obtain ⟨E,hE,hj'⟩ := inverse_lift hv hu hx hh ht hs he
    (fun z => filled_iter_iff e z _) hm hl hd hj
  refine ⟨E,hE,?_⟩
  filter_upwards [hj'] with z hz _ hZ
  have hn : A.symm z ∉ J := fun h => hZ (hz h)
  obtain ⟨d,k,hk⟩ := not_not.mp hn
  exact ⟨d,k,_,hk,by rw [deck_shift hd.forward,A.apply_symm_apply]⟩

theorem separate {ι : Type*} {D : ι → Set ℂ} (h : Separate M D) (hd : Deck A.symm L M) :
    Separate L (fun d => A '' D d) := by
  rintro i j z k ⟨w,hw,rfl⟩ ⟨u,hu,he⟩
  have hg := congrArg (⇑A.symm) he
  rw [A.symm_apply_apply,deck_shift hd,A.symm_apply_apply] at hg
  exact h hw (hg ▸ hu)

end LeanLibrary.PhysicalLiftSupport
