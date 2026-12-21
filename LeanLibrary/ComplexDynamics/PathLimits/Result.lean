module

public import LeanLibrary.ComplexDynamics.PathLimits.Clip
public import Mathlib.Topology.MetricSpace.Closeds

/-! PathLimits — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PathLimits

open Complex Function Set Filter Metric Topology

open TopologicalSpace LeanLibrary.JuliaPassage
open LeanLibrary.DecreasingContinua
local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {S T : Set ℂ} {x y : ℂ} {r : ℝ}

theorem sample_mem (hp : near P S) (hd : Tendsto d atTop atTop) {t : ℕ → J}
    (ht : Tendsto (fun n => P (d n) (t n)) atTop (𝓝 x)) : x ∈ S := by
  obtain ⟨l,z,hl,hz,h⟩ := hp d hd t
  exact (tendsto_nhds_unique (ht.comp hl) h).symm ▸ hz

theorem Limit.clip_limit (hp : Limit P S) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (hx : x ∈ S) (hy : y ∈ S) (hr : 0 < r) (hd : r < dist y x) :
    ∃ (l : ℕ → ℕ) (g : ℕ → J → J) (T : Set ℂ),
      Tendsto l atTop atTop ∧ (∀ n, Continuous (g n)) ∧
      T ⊆ S ∩ closedBall x r ∧ T.Nontrivial ∧
      Limit (fun n => P (l n) ∘ g n) T := by
  obtain ⟨s,hs⟩ := hp.attain x hx
  obtain ⟨t,ht⟩ := hp.attain y hy
  have hh := (ht.dist (tendsto_const_nhds (x := x))).eventually (lt_mem_nhds hd)
  obtain ⟨D,hD⟩ := eventually_atTop.mp
    (hc.and ((Metric.tendsto_nhds.mp hs r hr).and hh))
  let p (n : ℕ) := D+n
  have he : StrictMono p := fun _ _ h => Nat.add_lt_add_left h _
  have hn (i : ℕ) := hD (p i) (Nat.le_add_right _ _)
  choose g hg h₀ h₁ hg' using fun i => clip (hn i).1 (hn i).2.1 (hn i).2.2
  obtain ⟨d,T,hdt,hi,hl⟩ := select (P := fun i => P (p i) ∘ g i)
    (isCompact_closedBall x r) (fun i => (hn i).1.comp (hg i)) hg'
  have hu := he.tendsto_atTop.comp hdt
  refine ⟨p ∘ d,g ∘ d,T,hu,fun _ => hg _,subset_inter ?_ hi,?_,hl⟩
  · intro z hz
    obtain ⟨v,hv⟩ := hl.attain z hz
    exact sample_mem hp.outer hu (t := fun n => g (d n) (v n)) hv
  · have hm : x ∈ T := by
      refine sample_mem hl.outer tendsto_id (t := fun _ => 0) ?_
      simp only [id_eq,comp_apply,h₀]
      exact hs.comp hu
    obtain ⟨l,z,hl',hz,ht'⟩ := hl.outer id tendsto_id (fun _ => 1)
    have hh' : dist z x = r := by
      apply tendsto_nhds_unique (ht'.dist (tendsto_const_nhds (x := x)))
      exact tendsto_const_nhds.congr (fun i => (h₁ (d (l i))).symm)
    exact ⟨z,hz,x,hm,dist_pos.mp (hh'.trans_gt hr)⟩

end LeanLibrary.PathLimits
