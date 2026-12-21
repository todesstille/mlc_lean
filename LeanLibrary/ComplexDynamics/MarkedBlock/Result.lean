module

public import LeanLibrary.ComplexDynamics.MarkedBlock.Position

/-! Compactness and entry into the repelling chart for the first two inverse blocks off the exceptional endpoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlock

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem rectangle_compact : IsCompact rectangle := by
  have hc : IsClosed rectangle :=
    (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter
        (isClosed_le continuous_im.abs continuous_const))
  apply (isCompact_closedBall (0:ℂ) 14).of_isClosed_subset hc
  intro w hw
  obtain ⟨hl,hh,hi⟩ := hw
  rw [mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 14),norm2]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  nlinarith

variable (d : Data f S A j g G H)

include d in
theorem Data.continuous : ContinuousOn (physical j) rectangle :=
  d.physical_map.analytic.continuousOn.mono (fun _ hw => hw.1)

include d in
theorem Data.principal_continuous : ContinuousOn (CriticalPair.up ∘ G ∘ physical j) rectangle := by
  have hs := (firstOn d.inverse.first.toPrincipal).comp d.continuous (fun _ hw => d.band hw)
  intro w hw
  exact (up_analytic (d.inverse.left _ (d.band hw)).negative).continuousAt.comp_continuousWithinAt
    (f := G ∘ physical j) (hs _ hw)

include d in
theorem Data.companion_continuous : ContinuousOn (CriticalPair.up ∘ H ∘ physical j) rectangle := by
  have hs := d.inverse.continuous.comp d.continuous (fun _ hw => d.band hw)
  intro w hw
  exact (up_analytic (d.inverse.right _ (d.band hw)).negative).continuousAt.comp_continuousWithinAt
    (f := H ∘ physical j) (hs _ hw)

include d in
theorem Data.companion_entry (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ rectangle, (project (g^[n] (up (H (physical j w))))).re < R := by
  have hk := rectangle_compact.image_of_continuousOn d.companion_continuous
  have hi : (CriticalPair.up ∘ H ∘ physical j) '' rectangle ⊆ X := by
    rintro _ ⟨w,hw,rfl⟩;exact (d.companion hw).1
  filter_upwards [uniform_left hk hi R] with n hn
  exact fun w hw => hn d.inverse.branch _ (mem_image_of_mem _ hw)

include d in
theorem Data.principal_entry {K : Set ℂ} (hk : IsCompact K) (hi : K ⊆ rectangle)
    (hn : (2:ℂ) ∉ K) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ K, (project (g^[n] (up (G (physical j w))))).re < R := by
  have hc := hk.image_of_continuousOn (d.principal_continuous.mono hi)
  have he : (CriticalPair.up ∘ G ∘ physical j) '' K ⊆ X := by
    rintro _ ⟨w,hw,rfl⟩
    exact (d.principal (hi hw) (by intro h; exact hn (h ▸ hw))).1
  filter_upwards [uniform_left hc he R] with n hs
  exact fun w hw => hs d.inverse.branch _ (mem_image_of_mem _ hw)

end LeanLibrary.MarkedBlock
