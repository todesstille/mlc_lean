module

public import LeanLibrary.ComplexDynamics.EscapePaths.DeckPhase

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.NearParabolicFamily LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

def rightSide (b : ℤ) := {z : ℂ | 1 - (b:ℝ) < z.re}

theorem right_mem (h : u ∈ rightSide b) : u+b ∈ AttractingSector.target := by
  change 1 ≤ (u+b).re
  simp only [add_re,intCast_re]
  exact (sub_lt_iff_lt_add.mp h).le

theorem start_hol (h : Parametrization Qzero Z) (hu : u ∈ rightSide b) :
    AnalyticAt ℂ (fun z : ℂ => start Z (z+b)) u := by
  simp only [start,affine_zero]
  have ha := (h.analytic _ (right_mem hu)).comp
    (f := fun z : ℂ => z+b) (analyticAt_id.add analyticAt_const)
  exact (analyticAt_const.mul ha).add analyticAt_const

/-- Identify the exact ordinary inverse on the overlap by iterating a single
compact patch. The clock b is fixed before the choice of ordinary petal. -/
theorem match_start (hg : AnalyticOnNhd ℂ g down)
    (hc : ∀ z ∈ down, g z ∈ basin ∧ coord (g z) = z+b)
    (hs : ∀ z ∈ down, g (z+1) = Q (g z)) (h : Parametrization Qzero Z) :
    ∀ z ∈ down, z ∈ rightSide b → g z = start Z (z+b) := by
  have ht (w : ℂ) (hw : w ∈ down) (n : ℕ) : g (w+n) = Q^[n] (g w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,hs _ (by simpa [down] using hw),ih,iterate_succ_apply']
  have hi : -I ∈ down := by simp [down]
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (down_open.mem_nhds hi)
  have hk := (isCompact_closedBall _ _).image_of_continuousOn (hg.continuousOn.mono hd)
  have hb : g '' closedBall (-I) r ⊆ basin :=
    image_subset_iff.mpr fun w hw => (hc w (hd hw)).1
  obtain ⟨n,hn⟩ := (common_entry h hk hb).exists
  have he (w : ℂ) (hw : w ∈ closedBall (-I) r) :
      w+n ∈ rightSide b ∧ g (w+n) = start Z (w+n+b) := by
    have H := hn _ (mem_image_of_mem g hw)
    rw [(hc _ (hd hw)).2,add_right_comm,← ht _ (hd hw)] at H
    exact ⟨sub_lt_iff_lt_add.mpr (by simpa using H.1),H.2⟩
  have hm : -I + n ∈ down ∩ rightSide b :=
    ⟨by simp [down],(he _ (mem_closedBall_self hr.le)).1⟩
  have hh : g =ᶠ[𝓝 (-I+n)] fun z => start Z (z+b) := by
    have hs : ContinuousAt (fun z : ℂ => z-n) (-I+n) := continuousAt_id.sub continuousAt_const
    filter_upwards [hs.preimage_mem_nhds (show closedBall (-I) r ∈ 𝓝 (-I+n-n)
      by rw [add_sub_cancel_right]; exact closedBall_mem_nhds _ hr)] with z hz
    simpa using (he (z-n) hz).2
  have hv : Convex ℝ (rightSide b) := convex_halfSpace_gt Complex.reLm.isLinear _
  exact fun z hz hu => (hg.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => start_hol h hz.2) (down_convex.inter hv).isPreconnected hm hh ⟨hz,hu⟩

end LeanLibrary.EscapePaths
