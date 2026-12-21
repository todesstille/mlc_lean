module

public import LeanLibrary.ComplexDynamics.PullbackPair.Bounds

/-! Admissibility and size on both upper cubic branches. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PullbackPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem ellipse_at (hv : v ∈ patch) (hy : allowed (cover v ^ 2)) :
    ∃ t ∈ disk, separated (J t) ∧ param t = v^2 ∧ Q (J t) = -4/(cover v ^ 2) := by
  obtain ⟨z,hs,he⟩ := exterior_label hv
  have hh : Q z = -4/(cover v ^ 2) := by
    rw [← model_identity hs.1,he,square_model]
  have hl := hy.1.1
  have hu := hy.2
  rw [← hh] at hl hu
  obtain ⟨t,ht,ht'⟩ := ellipse_solution (exclude_annulus hs (by linarith) hu)
  exact ⟨t,ht,by rwa [ht'],by rwa [param_eq ht.1,ht'],by rwa [ht']⟩

theorem image_far (hφ : IsNormalizer φ) (ht : t ∈ disk)
    (hh : 34 ≤ ‖SectorPullback.image φ t‖) :
    ‖Q (J t) - SectorPullback.image φ t - 10‖ ≤ 5 := by
  have hn := normal_schlicht hφ
  have he : normal φ t ≠ 0 := by
    rw [← hn.map_zero]
    exact hn.injOn.ne (mem_ball_zero_iff.mpr (disk_small ht)) (mem_ball_self one_pos) ht.1
  have hq := (Complex.norm_bounds_of_isSchlicht hn (mem_ball_zero_iff.mpr (disk_small ht))).1
  have hp := hh
  rw [SectorPullback.image_eq,norm_div,le_div_iff₀ (norm_pos_iff.mpr he)] at hp
  norm_num at hp
  rw [div_le_iff₀ (by positivity)] at hq
  have hm : ‖t‖ < 1/5 := by
    have hl := mul_le_mul_of_nonneg_right hp (sq_nonneg (1+‖t‖))
    nlinarith [ht.2,norm_nonneg t]
  have hd : ‖SectorPullback.image φ t - J t‖ < 3 := by
    have hc := change_bound hφ ht (by norm_num) (le_refl _) hm.le
    norm_num at hc
    linarith [shift_size hφ,norm_le_norm_sub_add (SectorPullback.image φ t - J t) (shift φ)]
  have hs := model_near (show 29 < ‖J t‖ by linarith [norm_le_norm_sub_add (SectorPullback.image φ t) (J t)])
  rw [show Q (J t) - SectorPullback.image φ t - 10 =
      (Q (J t)-J t -10) - (SectorPullback.image φ t - J t) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

theorem image_inner (hφ : IsNormalizer φ) (ht : t ∈ disk) :
    1/20 < ‖SectorPullback.image φ t‖ := by
  have hn := normal_schlicht hφ
  have he : normal φ t ≠ 0 := by
    rw [← hn.map_zero]
    exact hn.injOn.ne (mem_ball_zero_iff.mpr (disk_small ht)) (mem_ball_self one_pos) ht.1
  have hq := (Complex.norm_bounds_of_isSchlicht hn (mem_ball_zero_iff.mpr (disk_small ht))).2
  rw [SectorPullback.image_eq,norm_div,lt_div_iff₀ (norm_pos_iff.mpr he)]
  norm_num
  have hp : ‖t‖ / (1-‖t‖)^2 < 21 := by
    rw [div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr (disk_small ht)))]
    nlinarith [ht.2]
  linarith

theorem patch_source (hv : v ∈ patch) (hy : allowed (cover v ^ 2)) : v^2 ∈ domainV := by
  obtain ⟨t,ht,_,he,_⟩ := ellipse_at hv hy
  rw [← he]; exact param_mem (mem_ball_zero_iff.mpr (disk_small ht))

theorem cubic_pulled (h : Represents f φ) (hv : v ∈ patch) (hy : allowed (cover v ^ 2)) :
    Pulled f (φ '' domainV) (cover v ^ 2) (φ (v^2)) := by
  have hm := patch_source hv hy
  have he : f (φ (v^2)) = cover v ^ 2 := (h.equation hm).trans (square_model v)
  obtain ⟨t,ht,hs,hp,hq⟩ := ellipse_at hv hy
  have hk : SectorPullback.image φ t = -4/φ (v^2) := by rw [SectorPullback.image,hp]
  refine ⟨mem_image_of_mem _ hm,he,?_,?_,?_⟩
  · rw [← hk]
    exact safe_image h.normal ht hs (hq.symm ▸ hy.1)
  · rw [← hk]
    exact image_inner h.normal ht
  · rw [← hk,← hq]
    exact image_far h.normal ht

end LeanLibrary.PullbackPair
