module

public import LeanLibrary.ComplexDynamics.PeriodTiles.Tile

/-! PeriodTiles — Pieces. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodTiles

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}

theorem floor_strip {a b : ℝ} (hb : 0 < b) (n : ℤ) :
    a - n*b ∈ Ico 0 b ↔ ⌊a/b⌋ = n := by
  rw [Int.floor_eq_iff,mem_Ico,le_div_iff₀ hb,div_lt_iff₀ hb]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem locate (hM : 0 < M.re) (z : ℂ) : ∃! k : ℤ × ℤ, z - shift M k ∈ tile M := by
  let m := ⌊z.re / M.re⌋
  let n := ⌊(z.im-m*M.im)/(2*Real.pi)⌋
  have he (k : ℤ × ℤ) :
      z-shift M k ∈ tile M ↔
        m = k.1 ∧ ⌊(z.im-k.1*M.im)/(2*Real.pi)⌋ = k.2 := by
    change (_ ∈ Ico _ _ ∧ _ ∈ Ico _ _) ↔ _
    rw [sub_re,shift_re,sub_im,shift_im,← sub_sub,floor_strip hM,
      floor_strip (by positivity : 0 < 2*Real.pi)]
  refine ⟨(m,n),(he _).mpr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨p,q⟩ hh
  obtain ⟨hp,hq⟩ := (he _).mp hh
  change m = p at hp
  subst p
  exact Prod.ext rfl hq.symm

def cut (M : ℂ) (s : Set ℂ) (k : ℤ × ℤ) :=
  s ∩ (fun z => z-shift M k) ⁻¹' tile M

def projected (M : ℂ) (s : Set ℂ) (k : ℤ × ℤ) :=
  (fun z => z+shift M k) ⁻¹' cut M s k

theorem in_projection : z ∈ projected M s k ↔ z ∈ tile M ∧ z + shift M k ∈ s := by
  simp only [projected,cut,mem_preimage,mem_inter_iff,add_sub_cancel_right,and_comm]

theorem cut_measurable (hs : MeasurableSet s) (M : ℂ) (k : ℤ × ℤ) :
    MeasurableSet (cut M s k) :=
  hs.inter ((measurable_tile M).preimage (measurable_id.sub_const _))

theorem projected_measurable (hs : MeasurableSet s) (M : ℂ) (k : ℤ × ℤ) :
    MeasurableSet (projected M s k) :=
  (cut_measurable hs M k).preimage (measurable_id.add_const _)

theorem union_cut (hM : 0 < M.re) (s : Set ℂ) : ⋃ k, cut M s k = s := by
  ext z
  exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,fun hz => by
    obtain ⟨k,hk,_⟩ := locate hM z
    exact mem_iUnion.mpr ⟨k,hz,hk⟩⟩

theorem disjoint_cut (hM : 0 < M.re) (s : Set ℂ) :
    Pairwise fun k j => Disjoint (cut M s k) (cut M s j) :=
  fun _ _ h => Set.disjoint_left.mpr fun z hk hj => h ((locate hM z).unique hk.2 hj.2)

theorem decompose (hM : 0 < M.re) (hs : MeasurableSet s) :
    volume s = ∑' k, volume (projected M s k) := by
  have he := measure_iUnion (μ:=volume) (disjoint_cut hM s) (cut_measurable hs M)
  simpa only [union_cut hM,projected,measure_preimage_add_right] using he

end LeanLibrary.PeriodTiles
