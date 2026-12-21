module

public import LeanLibrary.ComplexDynamics.TrapezoidTransport.Result

/-! Truncate at the dyadic heights and pass to the integral over the full sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PolygonTruncation

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

open LeanLibrary.TrapezoidGreen

variable {D : ℂ → ℂ} {Ω : Opens ℂ} {K : Set ℂ} {u : ℕ → ℂ → ℂ}

open LeanLibrary.TrapezoidTransport

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon LeanLibrary.SheetRayFormula
open LeanLibrary.ModelLayers LeanLibrary.NegligibleSeams
variable {n m : ℕ}

def shoulder := trapezoid 1 0 (1/16) (1/8)
def cone (n : ℕ) := trapezoid (-1) (1/2) (level n) (1/16)
def cut (n : ℕ) := shoulder ∪ cone n

theorem dyadic_limit : Tendsto (fun n : ℕ => level n) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const (show 0 < Real.log 2 from Real.log_pos (by norm_num)))
  simpa [level,Function.comp_def] using he.div_const 16

theorem shoulder_valid : Valid 1 0 (1/16) (1/8) := by
  refine ⟨by norm_num,fun x hx => ?_⟩
  unfold high low
  linarith [hx.2]

theorem cone_valid (n : ℕ) : Valid (-1) (1/2) (level n) (1/16) := by
  refine ⟨(level_anti (Nat.cast_nonneg n)).trans ?_,fun x hx => ?_⟩
  · norm_num [level]
  · unfold high low
    linarith [hx.1,level_pos n]

theorem shoulder_mem : z ∈ shoulder ↔
    1/16 ≤ z.re ∧ z.re ≤ 1/8 ∧ z.re ≤ z.im ∧ z.im ≤ 1-z.re := by
  simp [shoulder,TrapezoidIntegral.mem,low,high,and_assoc]

theorem cone_mem : z ∈ cone n ↔
    level n ≤ z.re ∧ z.re ≤ 1/16 ∧ 1/2-z.re ≤ z.im ∧ z.im ≤ 1/2+z.re := by
  simp only [cone,TrapezoidIntegral.mem,high,low,mem_Icc,and_assoc]
  rw [show -1*z.re+1/2 = 1/2-z.re by ring, show 1-(1/2-z.re) = 1/2+z.re by ring]

theorem growing : Monotone cut := by
  intro i j h z hz
  rcases hz with h'|h'
  · exact Or.inl h'
  · obtain ⟨ha,hb⟩ := cone_mem.mp h'
    exact Or.inr (cone_mem.mpr ⟨(level_anti (by exact_mod_cast h : (i:ℝ) ≤ j)).trans ha,hb⟩)

theorem shoulder_slit : shoulder ⊆ slit := by
  intro z hz
  obtain ⟨a,b,c,d⟩ := shoulder_mem.mp hz
  exact ⟨by linarith, by linarith,by linarith⟩

theorem cone_slit (n : ℕ) : cone n ⊆ slit := by
  intro z hz
  obtain ⟨a,b,c,d⟩ := cone_mem.mp hz
  exact ⟨(level_pos n).trans_le a, by linarith,by linarith⟩

theorem cut_slit (n : ℕ) : cut n ⊆ slit := union_subset shoulder_slit (cone_slit n)

theorem covered : polygon ⊆ ⋃ n, cut n := by
  intro z hz
  obtain ⟨hr,hh,hx,hy,hz⟩ := hz
  rcases hz with h|h
  · unfold height at h hh
    exact mem_iUnion.mpr ⟨0,Or.inl (shoulder_mem.mpr ⟨by linarith,by linarith,hx.le,hy.le⟩)⟩
  · unfold height at hh
    by_cases h' : 1/16 ≤ z.re
    · exact mem_iUnion.mpr ⟨0,Or.inl (shoulder_mem.mpr ⟨h',hh.le,hx.le,hy.le⟩)⟩
    obtain ⟨i,hi⟩ := (dyadic_limit.eventually (gt_mem_nhds hr)).exists
    obtain ⟨a,b⟩ := abs_lt.mp h
    exact mem_iUnion.mpr ⟨i,Or.inr (cone_mem.mpr ⟨le_of_lt hi,by linarith,by linarith,by linarith⟩)⟩

end LeanLibrary.PolygonTruncation
