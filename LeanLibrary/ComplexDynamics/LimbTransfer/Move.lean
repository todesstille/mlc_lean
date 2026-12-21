module

public import LeanLibrary.ComplexDynamics.LimbTransfer.Comparison

/-! Moving a connected subset and the lower bound between arbitrary logarithmic lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbTransfer

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem move (hr : SmallAngles r) (hs : IsConnected S) (hx : x ∈ closure S)
    (hy : param y = param x) (hv : V ⊆ outside) (hc : IsCompact V)
    (hm : MapsTo param S V) (hp : param x ∈ V)
    (hd : ∀ u ∈ S, ∀ v ∈ S, dist u v < r) :
    ∃ B, IsConnected B ∧ y ∈ closure B ∧ param '' B = param '' S ∧
      ∀ D, Bornology.IsBounded D → B ⊆ D → diam S ≤ 40 * diam D := by
  obtain ⟨s,h₁,h₂⟩ := two_choices x
  obtain ⟨t,h₃,h₄⟩ := two_choices y
  have hp' : param y ∈ V := hy.symm ▸ hp
  have e : Section (sectionAt s x) V :=
    ⟨hv,hc,fun c h => section_continuous h₁ x (hv h),
      fun c h => section_value h₁ (hv hp) h₂ (hv h)⟩
  have hi := e.includes hs.isPreconnected hm hx (show x ∈ sectionAt s x '' V from
    ⟨_,hp,section_center _ _⟩)
  have he (u) (hu : u ∈ S) : turn u = branch s (param u) :=
    (congrArg turn (e.on_sheet (hi hu)).2.symm).trans (section_turn h₁ (hv hp) h₂ (hv (hm hu)))
  let f := sectionAt t y ∘ param
  have ht (u) (hu : param u ∈ V) : ContinuousAt f u :=
    (section_continuous h₃ y (hv hu)).comp (param_analytic u).continuousAt
  have hj (u) (hu : u ∈ S) : turn (f u) = branch t (param u) :=
    section_turn h₃ (hv hp') h₄ (hv (hm hu))
  have hi' : f x = y := by unfold f;rw [comp_apply,← hy,section_center]
  refine ⟨f '' S,hs.image _ (fun u hu => (ht u (hm hu)).continuousWithinAt),
    hi' ▸ mem_closure_image (ht x hp) hx,?_,?_⟩
  · rw [image_image]
    exact Set.image_congr fun u hu => section_value h₃ (hv hp') h₄ (hv (hm hu))
  intro D hD hi'
  apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg)
  intro u hu v hv'
  rw [dist_eq_norm]
  exact (compare hr h₁ h₃ (hv (hm hv')) (by rw [← dist_eq_norm];exact hd u hu v hv')
    (he u hu) (he v hv') (hj u hu) (hj v hv')).trans (mul_le_mul_of_nonneg_left
    (by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem hD (hi' (mem_image_of_mem f hu)) (hi' (mem_image_of_mem f hv'))) (by norm_num))

end LeanLibrary.LimbTransfer
