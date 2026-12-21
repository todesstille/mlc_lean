module

public import LeanLibrary.ComplexDynamics.SheetVariation.Result

/-! Summable products of oscillation and conformal speed on compact chart regions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactSheetCosts









open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
open LeanLibrary.LiftSmoothing LeanLibrary.WindowSlices LeanLibrary.SchlichtDiskBounds
variable {e M L x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
variable {a b c d δ : ℝ} {Y : ℂ ≃ₜ ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

theorem enclose (hk : IsCompact K) (hp : K ⊆ half) :
    ∃ a b c d δ : ℝ, 0 < a ∧ 0 < δ ∧ K ⊆ inner a b c d δ := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,3,1,3,1,one_pos,one_pos,h ▸ empty_subset _⟩
  obtain ⟨u,hu,hm⟩ := hk.exists_isMinOn h continuous_re.continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let t := u.re/2
  have ht := half_pos (show 0 < u.re from hp hu)
  refine ⟨t,C+t,-C-t,C+t,t,ht,ht,fun z hz => mem.mpr ?_⟩
  have hre := le_trans (abs_re_le_norm z) (hC z hz)
  have him := abs_le.mp ((abs_im_le_norm z).trans (hC z hz))
  have hl : u.re ≤ z.re := hm hz
  dsimp [t]
  exact ⟨⟨by linarith,by linarith [le_abs_self z.re]⟩,by linarith [him.1],by linarith [him.2]⟩

theorem convex (a b c d : ℝ) : Convex ℝ (window a b c d) := by
  rw [show window a b c d = ({z : ℂ | a ≤ z.re} ∩ {z | z.re ≤ b}) ∩
    ({z | c ≤ z.im} ∩ {z | z.im ≤ d}) by ext z;exact mem]
  exact ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
    ((convex_halfSpace_im_ge c).inter (convex_halfSpace_im_le d))

theorem in_half (ha : 0 < a) : window a b c d ⊆ half :=
  fun _ hz => ha.trans_le (mem.mp hz).1.1

theorem disk (i : 𝓕) (ha : 0 < a) (hz : z ∈ window a b c d) : Disk (A.map i) z a :=
  ⟨ha,(A.full i).sheet.analytic.mono (ExteriorPiece.in_upper (mem.mp hz).1.1),
    (A.full i).inj.mono (ExteriorPiece.in_upper (mem.mp hz).1.1)⟩

theorem distortion (ha : 0 < a) (b c d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : 𝓕), ∀ x ∈ window a b c d, ∀ y ∈ window a b c d,
      ‖deriv (A.map i) x‖ / C ≤ ‖deriv (A.map i) y‖ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (diam (window a b c d)/(a/2)) (by norm_num : (1:ℝ)<2)
  refine ⟨17^(2^n:ℕ),by positivity,fun i x hx y hy => ?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact LayerDistortion.chain (convex ..) (fun _ hz => disk A i ha hz) hy hx
    ((dist_le_diam_of_mem (compact ..).isBounded hy hx).trans
      ((div_lt_iff₀ (half_pos ha)).mp hn).le)

end LeanLibrary.CompactSheetCosts
