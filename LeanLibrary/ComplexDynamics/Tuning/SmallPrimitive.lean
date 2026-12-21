module

public import LeanLibrary.ComplexDynamics.Tuning.PrimitiveDefect

/-! A cardinality obstruction to defects up to exact period three. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization LeanLibrary.ParabolicRoots
open LeanLibrary.CenterPolynomial LeanLibrary.ParabolicAccessPeriod LeanLibrary.CenterRootBijection
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains

variable {c d w x u v : ℂ} {m n k : ℕ} {α β : ℝ} {D J K : Set ℂ}

theorem primary_center {θ : ℚ} (ht : 1 < θ.den) :
    ∃ d ∈ centersAt θ.den, ¬ primitiveAt θ.den d ∧
      ∃ r, CenterRoot d r ∧ Parabolic θ.den r ∧
        ∀ x, UnitTime r x θ.den → value 1 (r,x) = rotation θ := by
  obtain ⟨⟨D,r⟩,hs,_⟩ := rational_step one_pos ht (cardioid_component fixed_locus)
  obtain ⟨hr,he⟩ := LeanLibrary.SatelliteRootData.root_data one_pos ht (angle_order θ) hs
  rw [one_mul] at hr he
  obtain ⟨d,hd,hp⟩ := center_exists hr.1
  refine ⟨d,hp,?_,r,⟨_,_,hp,hd,hr⟩,hr.2.2,fun x hx => (he x hx).2⟩
  rintro ⟨_,K,hK,hi,hn⟩
  have hh := same_child hr.1 hK (subset_closure hd) (subset_closure hi)
  subst K
  exact hn ⟨1,mainCardioid,ht,(component_iff (locus_eq _)).mp (cardioid_component fixed_locus),
    r,hs.2.1⟩

theorem den_third : (1/3 : ℚ).den = 3 := by rw [one_div,Rat.inv_ofNat_den]

theorem third_turns : rotation (1/3) ≠ rotation (-(1/3)) := by
  have hp := angle_order (1/3)
  rw [den_third] at hp
  have he : rotation (1/3) * rotation (-(1/3)) = 1 := by
    unfold rotation
    rw [← Complex.exp_add, Rat.cast_neg,mul_neg,add_neg_cancel,Complex.exp_zero]
  intro hi
  rw [← hi,← sq] at he
  exact hp.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ) ≠ 0) (by decide) he

theorem two_satellite_centers :
    ∃ a b, a ≠ b ∧ a ∈ centersAt 3 ∧ b ∈ centersAt 3 ∧
      ¬ primitiveAt 3 a ∧ ¬ primitiveAt 3 b := by
  have hw := primary_center (θ:=1/3) (by rw [den_third]; decide)
  have ht := primary_center (θ:= -(1/3)) (by rw [Rat.den_neg_eq_den,den_third]; decide)
  rw [den_third] at hw
  rw [Rat.den_neg_eq_den,den_third] at ht
  obtain ⟨a,ha,hn,c,hc,hp,hx⟩ := hw
  obtain ⟨b,hb,hm,d,hd,_,hy⟩ := ht
  refine ⟨a,b,?_,ha,hb,hn,hm⟩
  intro he
  subst b
  obtain rfl := same_center_root hc hd
  obtain ⟨x,ht⟩ := unit_witness hp
  exact third_turns ((hx x ht).symm.trans (hy x ht))

theorem zero_center : (0:ℂ) ∈ centersAt 1 :=
  minimalPeriod_eq_one_iff_isFixedPt.mpr (by simp [IsFixedPt,quadraticMap])

theorem centers_different (ha : c ∈ centersAt n) (hb : d ∈ centersAt k) (hn : n ≠ k) : c ≠ d := by
  rintro rfl
  exact hn ((show minimalPeriod (quadraticMap c) 0 = n from ha).symm.trans hb)

theorem primitive_small (hn : n ≤ 3) (hp : 0 < n) :
    {d | primitiveAt n d}.Subsingleton := by
  have hf := (center_count hp).1
  have he := (center_count hp).2
  have hs : {d | primitiveAt n d} ⊆ returnCenters n :=
    fun _ hd => exact_subset (dvd_refl n) hd.1
  intro u hu v hv
  change primitiveAt n u at hu
  change primitiveAt n v at hv
  by_contra huv
  have ht : ({u,v} : Set ℂ) ⊆ returnCenters n := insert_subset (hs hu) (singleton_subset_iff.mpr (hs hv))
  have hi := Set.ncard_pair huv
  by_cases hn' : n = 1
  · have hh := Set.ncard_le_ncard ht hf
    rw [hi,he,hn'] at hh
    norm_num at hh
  have hz : (0:ℂ) ∉ ({u,v} : Set ℂ) := by
    simp [centers_different zero_center hu.1 (Ne.symm hn'),centers_different zero_center hv.1 (Ne.symm hn')]
  have hj := Set.ncard_insert_of_notMem hz
  have hk := insert_subset (exact_subset (one_dvd n) zero_center) ht
  by_cases h2 : n = 2
  · have hh := Set.ncard_le_ncard hk hf
    rw [hj,hi,he,h2] at hh
    norm_num at hh
  have h3 : n = 3 := by omega
  subst n
  obtain ⟨a,b,hab,ha,hb,han,hbn⟩ := two_satellite_centers
  have ha' : a ∉ ({0,u,v} : Set ℂ) := by
    simp [centers_different ha zero_center (by decide),show a ≠ u from fun h => han (h ▸ hu),
      show a ≠ v from fun h => han (h ▸ hv)]
  have hb' : b ∉ ({a,0,u,v} : Set ℂ) := by
    simp [Ne.symm hab,centers_different hb zero_center (by decide),show b ≠ u from fun h => hbn (h ▸ hu),
      show b ≠ v from fun h => hbn (h ▸ hv)]
  have h5 := insert_subset (exact_subset (dvd_refl 3) hb)
    (insert_subset (exact_subset (dvd_refl 3) ha) hk)
  have hh := Set.ncard_le_ncard h5 hf
  rw [Set.ncard_insert_of_notMem hb',Set.ncard_insert_of_notMem ha',hj,hi,he] at hh
  norm_num at hh

theorem Seed.through_three (h : Seed α β m w J) (hD : IsComponent n D) (hn : n ≤ 3)
    (hd : d ∈ closure D) : ∃! c, StraightensTo α β m w c d := by
  by_contra hb
  obtain ⟨k,hk,hkn,⟨a,ha,ha'⟩,b,hb,hb'⟩ := h.primitive_defect hD hd hb
  have hh : a = b := primitive_small (hkn.trans hn) hk ha hb
  rw [hh] at ha'
  exact hb'.nonempty.ne_empty ha'

end LeanLibrary.Tuning
