module

public import LeanLibrary.ComplexDynamics.EscapePaths.Run

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {E : Type*} [TopologicalSpace E] [T2Space E] {P : E → ℂ} {f : ℝ → ℂ} {e : E}
variable {b c t : ℝ} {g h : ℝ → E}

theorem glue_runs (q : IsLocalHomeomorph P)
    (hh : ∀ t < b, ∃ c > t, ∃ g, Run P f e c g) : ∃ g, Run P f e b g := by
  classical
  let G (t : ℝ) (x : E) := ∃ c > t, ∃ g, Run P f e c g ∧ g t = x
  have hex (t : ℝ) (ht : t < b) : ∃ x, G t x := by
    obtain ⟨c,hc,g,hg⟩ := hh _ ht
    exact ⟨g t,c,hc,g,hg,rfl⟩
  let : Nonempty E := ⟨e⟩
  choose! H hH using hex
  refine ⟨H,?_,?_,?_⟩
  · intro t ht
    obtain ⟨c,hc,g,hg,_⟩ := hH t ht
    have hc' : ContinuousAt g t := hg.cont.continuousAt (isOpen_Iio.mem_nhds hc)
    apply ContinuousAt.continuousWithinAt
    apply hc'.congr
    filter_upwards [isOpen_Iio.mem_nhds hc,isOpen_Iio.mem_nhds ht] with z hz hz'
    obtain ⟨a,ha,h,hh,he⟩ := hH z hz'
    exact (hg.unique q hh hz ha).trans he
  · intro t ht
    obtain ⟨c,hc,g,hg,he⟩ := hH t ht
    rw [← he,hg.over _ hc]
  · intro t ht hn
    obtain ⟨c,hc,g,hg,he⟩ := hH t ht
    rw [← he,hg.start _ hc hn]

/-- A local homeomorphism with continuation at finite stopping times
admits a lift on the whole unit interval. -/
theorem maximal_run (q : IsLocalHomeomorph P) (hf : Continuous f)
    (he : ∀ t < 0, P e = f t)
    (hc : ∀ b ≥ 0, ∀ g, Run P f e b g → ∃ w, P w = f b ∧ Tendsto g (𝓝[<] b) (𝓝 w)) :
    ∃ g, Run P f e 2 g := by
  let T := {b | ∃ g, Run P f e b g}
  have h0 : (0 : ℝ) ∈ T := ⟨fun _ => e,continuousOn_const,he,fun _ _ _ => rfl⟩
  by_contra hn
  have hb : BddAbove T := by
    refine ⟨2,fun b hb => le_of_not_gt fun h => ?_⟩
    obtain ⟨g,hg⟩ := hb
    exact hn ⟨g,hg.cont.mono (Iio_subset_Iio h.le),fun _ ht => hg.over _ (ht.trans h),
      fun _ ht => hg.start _ (ht.trans h)⟩
  have hs : 0 ≤ sSup T := le_csSup hb h0
  obtain ⟨g,hg⟩ := glue_runs (e := e) (f := f) (b := sSup T) q (fun t ht => by
    obtain ⟨c,hc,ht'⟩ := exists_lt_of_lt_csSup (show T.Nonempty from ⟨0,h0⟩) ht
    exact ⟨c,ht',hc⟩)
  obtain ⟨w,hw,hg'⟩ := hc _ hs _ hg
  obtain ⟨c,hle,he'⟩ := hg.extend q hf hs hw hg'
  exact not_lt_of_ge (le_csSup hb (show c ∈ T from he')) hle

end LeanLibrary.EscapePaths
