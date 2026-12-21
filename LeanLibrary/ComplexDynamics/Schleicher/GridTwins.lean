module

public import LeanLibrary.ComplexDynamics.Schleicher.TipCycles

/-! Parity of periodic grids between two inseparable directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.GapParameters LeanLibrary.RayExceptions
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicParameterLanding
open LeanLibrary.SatelliteSimplicity LeanLibrary.WindowFrontier LeanLibrary.PeriodicDirections

variable {x y u v : ℂ} {w : ℂ} {n : ℕ} {l t : ℝ} {e : ℝ}

/-- Distinct directions, each of which is the other's unique companion. -/
def Twins (u v : ℂ) : Prop :=
  u ≠ v ∧ ∃ c : ℂ, parameterAccess c = {u,v}

theorem Twins.flip (h : Twins u v) : Twins v u := by
  obtain ⟨hn,c,h⟩ := h
  exact ⟨hn.symm,c,h.trans (pair_comm _ _)⟩

theorem Twins.unique (h : Twins u v) (g : Twins u w) : v = w := by
  obtain ⟨hn,c,hc⟩ := h
  obtain ⟨hm,d,hd⟩ := g
  have he : c = d := parameter_landing_unique
    (show u ∈ parameterAccess c by rw [hc]; simp).1
    (show u ∈ parameterAccess d by rw [hd]; simp).1
  subst d
  have hv : v ∈ parameterAccess c := by rw [hc]; simp
  rw [hd,mem_insert_iff,mem_singleton_iff] at hv
  exact hv.resolve_left hn.symm

/-- An interval between nonperiodic directions touching the same
periodic fiber cannot bisect the two accesses to a parabolic root. -/
theorem grid_twin (hl : 0 < l) (ht : t < 1)
    (hx : x ∈ impression (direction l)) (hy : y ∈ impression (direction t))
    (hX : ∀ R : Root, x ≠ R.point) (hY : ∀ R : Root, y ≠ R.point)
    (ha : ∀ k : ℕ, 0 < k → squareIter k (direction l) ≠ direction l)
    (hb : ∀ k : ℕ, 0 < k → squareIter k (direction t) ≠ direction t)
    (hf : y ∈ periodicFiber x) (hn : 0 < n) (he : e ∈ Ioo l t)
    (hu : squareIter n (direction e) = direction e) :
    ∃ f ∈ Ioo l t, squareIter n (direction f) = direction f ∧
      Twins (direction e) (direction f) := by
  have he' : e ∈ Ioo (0:ℝ) 1 := ⟨hl.trans he.1,he.2.trans ht⟩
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
  have hh : x ∈ side h ↔ y ∈ side h := by
    by_contra ho
    exact hf.2 ((periodic_iff (impression_member (direction_norm _) hx) hf.1).mpr
      ⟨Q,h,hX Q,hY Q,ho⟩)
  have side_test {z : ℂ} {s : ℝ} (hz : z ∈ impression (direction s))
      (hs : s ∈ Ioo (0:ℝ) 1) (hz' : z ≠ Q.point)
      (hs' : squareIter n (direction s) ≠ direction s) :
      z ∈ side h ↔ s ∈ Ioo a b := by
    rw [side,impression_side F.wake (direction_norm _) hz hz'
      (fun he => hs' (by rw [he]; exact he₁))
      (fun he => hs' (by rw [he]; exact he₂)),hgap]
    refine ⟨?_,fun h => mem_image_of_mem direction h⟩
    rintro ⟨s',hs'',heq⟩
    have hu : s' ∈ Ico (0:ℝ) 1 := ⟨(hab.left.1.trans hs''.1).le,hs''.2.trans hab.right.2⟩
    rwa [← unit_lift_unique hu (Ioo_subset_Ico_self hs) heq]
  have hlt := he.1.trans he.2
  rw [side_test hx ⟨hl,hlt.trans ht⟩ (hX Q) (ha _ hn),
    side_test hy ⟨hl.trans hlt,ht⟩ (hY Q) (hb _ hn)] at hh
  have hh' : parameterAccess Q.point = {direction a,direction b} := by
    rw [root_access F.wake,h₁,h₂]
  have hne := arc_end_distinct hle (by linarith [hab.left.1,hab.right.2])
  rw [hh',mem_insert_iff,mem_singleton_iff] at hm
  rcases hm with heq|heq
  · obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he') (Ioo_subset_Ico_self hab.left) heq
    refine ⟨b,⟨he.1.trans hle,lt_of_not_ge ?_⟩,by rw [h₂]; exact he₂,hne,Q.point,hh'⟩
    intro hbt
    have hbt' := hbt.lt_of_ne (by rintro rfl; apply hb _ hn; rw [h₂]; exact he₂)
    exact he.1.not_ge (hh.mpr ⟨he.2,hbt'⟩).1.le
  obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he') (Ioo_subset_Ico_self hab.right) heq
  refine ⟨a,⟨lt_of_not_ge ?_,hle.trans he.2⟩,by rw [h₁]; exact he₁,hne.symm,
    Q.point,hh'.trans (pair_comm _ _)⟩
  intro hal
  have hal' := hal.lt_of_ne (by rintro rfl; apply ha _ hn; rw [h₁]; exact he₁)
  exact he.2.not_ge (hh.mp ⟨hal',he.1⟩).2.le

end LeanLibrary.Schleicher
