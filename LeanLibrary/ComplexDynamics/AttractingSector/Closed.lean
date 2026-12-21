module

public import LeanLibrary.ComplexDynamics.AttractingSector.Chords

/-! Closed image and univalence on the entire nonconvex sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem sector_inj (hg : Tilted f g) : InjOn g sector := by
  intro z hz w hw he
  have hh := (sector_length hg hz hw).1
  rw [he,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-w)]))

theorem sector_image_closed (hg : Tilted f g) : IsClosed (g '' sector) := by
  let _ : IsClosed sector := sector_closed
  have hu : LipschitzWith 1 (sector.domRestrict g) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z w
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    change ‖g z.val - g w.val‖ ≤ ‖z.val-w.val‖
    linarith [(sector_length hg z.property w.property).2,norm_nonneg (z.val-w.val)]
  have hl : AntilipschitzWith 46 (sector.domRestrict g) := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro z w
    rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    change ‖z.val-w.val‖ ≤ (↑(46 : NNReal) : ℝ) * ‖g z.val - g w.val‖
    norm_num
    linarith [(sector_length hg z.property w.property).1,norm_nonneg (g z.val-g w.val)]
  rw [← range_domRestrict]
  exact hl.isClosed_range hu.uniformContinuous

theorem regular (hg : Tilted f g) (hz : z ∈ sector) : deriv g z ≠ 0 := by
  have h : 0.045 ≤ (deriv g z).re := by
    rcases hz with h|h
    · exact hg.real upper_direction (wing_deep upper_direction h)
    · exact hg.real lower_direction (wing_deep lower_direction h)
  intro he
  rw [he,zero_re] at h
  linarith

theorem open_at (hg : Tilted f g) (hz : z ∈ interior sector) :
    g z ∈ interior (g '' sector) := by
  have hn := interior_subset hz
  rw [mem_interior_iff_mem_nhds,
    ← (sector_coord hg z hn).hasStrictDerivAt.map_nhds_eq (regular hg hn)]
  exact Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hz)

end LeanLibrary.AttractingSector
