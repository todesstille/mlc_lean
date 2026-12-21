module

public import LeanLibrary.ComplexDynamics.LayerDistortion.Result

/-! The standard square sum and a common window for all canonical sheets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelSquareSum

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseGeometry
open LeanLibrary.BackwardTurns LeanLibrary.ZeroRayTurns LeanLibrary.ContinuousZeroTurns
open LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets LeanLibrary.OppositeLanding
open LeanLibrary.QuadrantMotion LeanLibrary.BackwardProgress LeanLibrary.SchlichtTurn
variable {α : ℚ} {z c : ℂ} {P Q X Y d : ℝ} {M : ℂ} {V B : ℂ → ℂ}
variable {p n : ℕ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.SheetTurns

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
variable {k m l : ℕ} {s : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}

open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles
variable {x y w : ℂ}

def center (k : ℕ) : ℂ := (3*level k/2 : ℝ) + I/2
def width (k : ℕ) := level k/4

theorem width_pos (k : ℕ) : 0 < width k := div_pos (level_pos _) (by norm_num)
theorem center_re (k : ℕ) : (center k).re = 3*level k/2 := by simp [center]
theorem center_im (k : ℕ) : (center k).im = 1/2 := by simp [center]

theorem center_mem (k : ℕ) : center k ∈ layer k := by
  have ht := ModelLayers.upper k
  have hp := level_pos k
  rw [layer,mem_ofPred_eq,center_re,center_im]
  exact ⟨by linarith,by linarith,by linarith,by linarith,Or.inr (by rw [sub_self,abs_zero];linarith)⟩

theorem convex (k : ℕ) : Convex ℝ (layer k) := by
  rintro x ⟨hx,hx',hi,hj,hk⟩ y ⟨hy,hy',hi',hj',hk'⟩ a b ha hb he
  have add {s t u v : ℝ} (h : s ≤ t) (h' : u ≤ v) : a*s+b*u ≤ a*t+b*v :=
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  have he' (v : ℝ) : a*v+b*v = v := by rw [← add_mul,he,one_mul]
  simp only [layer,mem_ofPred_eq,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  refine ⟨(he' _).symm.trans_le (add hx hy),(add hx' hy').trans_eq (he' _),
    add hi hi',by linarith [add hj hj'],?_⟩
  by_cases hn : k = 0
  · exact Or.inl hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hk.resolve_left hn)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hk'.resolve_left hn)
  exact Or.inr (abs_le.mpr ⟨by linarith [add h₁ h₃],by linarith [add h₂ h₄]⟩)

theorem close_coords (hy : y ∈ ball w (width k)) :
    |y.re-w.re| < level k/4 ∧ |y.im-w.im| < level k/4 := by
  rw [mem_ball,dist_eq_norm] at hy
  exact ⟨(abs_re_le_norm (y-w)).trans_lt hy,(abs_im_le_norm (y-w)).trans_lt hy⟩

theorem buffer (hw : w ∈ layer k) : ball w (width k) ⊆ slit := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := close_coords hy
  rcases hw with ⟨hw,_,hi,hj,_⟩
  have hr := abs_lt.mp h₁
  have hs := abs_lt.mp h₂
  exact ⟨by linarith [level_pos k],by linarith [level_pos k],by linarith [level_pos k]⟩

theorem within (hy : y ∈ ball (center k) (width k)) :
    y ∈ polygon ∧ level k < y.re ∧ y.re < 2*level k := by
  obtain ⟨h₁,h₂⟩ := close_coords hy
  rw [center_re] at h₁
  rw [center_im] at h₂
  have hr := abs_lt.mp h₁
  have hs := abs_lt.mp h₂
  have ht := ModelLayers.upper k
  have hp := level_pos k
  exact ⟨⟨by linarith,by unfold SquaringPolygon.height;linarith,by linarith,
    by linarith,Or.inr (by linarith)⟩,by linarith,by linarith⟩

end LeanLibrary.ModelSquareSum
