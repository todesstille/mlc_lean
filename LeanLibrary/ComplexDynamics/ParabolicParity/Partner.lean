module

public import LeanLibrary.ComplexDynamics.HornLimit.Result
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! Grid parity for rays landing at the same parabolic parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicParity

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.GapParameters LeanLibrary.RayExceptions
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicParameterLanding
open LeanLibrary.SatelliteSimplicity LeanLibrary.WindowFrontier LeanLibrary.PeriodicDirections

variable {x y u v : ℂ} {w : ℂ} {n : ℕ} {l t : ℝ} {e : ℝ}


open LeanLibrary.Schleicher
variable {q k : ℕ} {c : ℂ}

open LeanLibrary.ExteriorSector LeanLibrary.WindowPullback LeanLibrary.FarAsymptotic
open LeanLibrary.OutsideGap LeanLibrary.PrimaryRayPeriod LeanLibrary.ParabolicRoots

/-- For radial landings this holds immediately. For other approaches
we only use impressions at angles that are not periodic. -/
def Touch (c : ℂ) (t : ℝ) :=
  c ∈ impression (direction t) ∧
  ∀ n : ℕ, 0 < n → squareIter n (direction t) = direction t → ParameterLands (direction t) c

theorem touches (ht : ParameterLands (direction t) c) : Touch c t :=
  ⟨landing_in_impression (direction_norm _) ht,fun _ _ _ => ht⟩

theorem partner (hl : 0 ≤ l) (ht : t < 1)
    (hx : Touch c l) (hy : Touch c t)
    (hn : 0 < n) (he : e ∈ Ioo l t)
    (hu : squareIter n (direction e) = direction e)
    (hmiss : ¬ ParameterLands (direction e) c) :
    ∃ f ∈ Ioo l t, squareIter n (direction f) = direction f ∧
      ¬ ParameterLands (direction f) c ∧ Twins (direction e) (direction f) := by
  have he' : e ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_lt he.1,he.2.trans ht⟩
  have hp : periodicDirection n (direction e) := ⟨direction_norm _,hu⟩
  obtain ⟨r,hr,_⟩ := periodic_parameter_landing hn hp
  obtain ⟨k,hk,D,hD,_⟩ := (PeriodicParameterLanding.landing_parabolic hn hp hr).2.2
  let Q : Root := ⟨r,k,hD.2.2⟩
  have hm : direction e ∈ parameterAccess Q.point := ⟨hr,n,hn,hp⟩
  have h : Q ≠ cusp := by
    intro heq
    rw [heq,show cusp.point = 1/4 from rfl,cusp_access] at hm
    exact arc_end_distinct he'.1 (by linarith [he'.2]) (by simpa [direction] using
      (mem_singleton_iff.mp hm).symm)
  let F := frame h
  obtain ⟨a,b,hab,hle,h₁,h₂,hgap⟩ := normalize_gap F.wake F.narrow
  rw [min_eq_left hle.le,max_eq_right hle.le] at hgap
  have hg := (root_portrait F.wake).2.choose_spec
  have hd : F.m+1 ∣ n := F.length.symm ▸ (show Q.time ∣ n from hk)
  have he₁ := (periodic_multiple (period_of_return hg.leftReturn) hd).2
  have he₂ := (periodic_multiple (period_of_return hg.rightReturn) hd).2

  have hne : c ≠ Q.point := fun h' => hmiss (h'.symm ▸ hm.1)
  have hh' : parameterAccess Q.point = {direction a,direction b} := by
    rw [root_access F.wake,h₁,h₂]
  have ha : ParameterLands (direction a) Q.point :=
    (show direction a ∈ parameterAccess Q.point by rw [hh'];simp).1
  have hb : ParameterLands (direction b) Q.point :=
    (show direction b ∈ parameterAccess Q.point by rw [hh'];simp).1
  have sides {s : ℝ} (hz : Touch c s) (hs : s ∈ Ico (0:ℝ) 1) :
      (c ∈ side h ↔ s ∈ Ioo a b) ∧ s ≠ a ∧ s ≠ b := by
    have hu : direction s ≠ direction a := fun e => hne
      (parameter_landing_unique (hz.2 n hn (by rw [e,h₁];exact he₁)) (e.symm ▸ ha))
    have hv : direction s ≠ direction b := fun e => hne
      (parameter_landing_unique (hz.2 n hn (by rw [e,h₂];exact he₂)) (e.symm ▸ hb))
    refine ⟨?_,fun e => hu (congrArg direction e),fun e => hv (congrArg direction e)⟩
    rw [side,impression_side F.wake (direction_norm _) hz.1 hne
      (h₁ ▸ hu) (h₂ ▸ hv),hgap]
    refine ⟨?_,fun h => mem_image_of_mem direction h⟩
    rintro ⟨s',hs',heq⟩
    have hu' : s' ∈ Ico (0:ℝ) 1 := ⟨(hab.left.1.trans hs'.1).le,hs'.2.trans hab.right.2⟩
    rwa [← unit_lift_unique hu' hs heq]
  have hlt := he.1.trans he.2
  obtain ⟨hl',hla,hlb⟩ := sides hx ⟨hl,hlt.trans ht⟩
  obtain ⟨ht',hta,htb⟩ := sides hy ⟨hl.trans hlt.le,ht⟩
  have hh := hl'.symm.trans ht'
  have hab' := arc_end_distinct hle (by linarith [hab.left.1,hab.right.2])
  rw [hh',mem_insert_iff,mem_singleton_iff] at hm
  rcases hm with heq|heq
  · obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he') (Ioo_subset_Ico_self hab.left) heq
    refine ⟨b,⟨he.1.trans hle,lt_of_not_ge ?_⟩,by rw [h₂]; exact he₂,
      fun h => hne (parameter_landing_unique h hb),hab',Q.point,hh'⟩
    intro hbt
    exact he.1.not_ge (hh.mpr ⟨he.2,hbt.lt_of_ne htb⟩).1.le
  obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he') (Ioo_subset_Ico_self hab.right) heq
  refine ⟨a,⟨lt_of_not_ge ?_,hle.trans he.2⟩,by rw [h₁]; exact he₁,
    fun h => hne (parameter_landing_unique h ha),hab'.symm,Q.point,hh'.trans (pair_comm _ _)⟩
  intro hal
  exact he.2.not_ge (hh.mp ⟨hal.lt_of_ne hla.symm,he.1⟩).2.le

end LeanLibrary.ParabolicParity
