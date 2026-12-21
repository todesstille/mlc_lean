module

public import LeanLibrary.ComplexDynamics.TransitOrigin.Sync

/-! TransitOrigin — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitOrigin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

/-- The translation ambiguity disappears simultaneously at all offsets. -/
theorem independent (hl : (L : Filter ℕ) ≤ atTop) (hm : (M : Filter ℕ) ≤ atTop)
    (x : ℂ) (m : ℕ) : clock L m x = clock M m x := by
  have hh := ((difference hl 0 base).sub (difference hm 0 base)).add (synchronized hl hm)
  rw [sub_self,zero_add] at hh
  have ht : Tendsto (fun n => raw L n 0 - raw M n 0) atTop (𝓝 0) := by
    exact hh.congr fun n => by abel
  have ht' := rigid (evolution hl 0) (evolution hm 0) ht
  simpa using TransitAlignment.transport hl hm ht' x m

def canonical : ℂ → ℂ := clock (Ultrafilter.of atTop) 0

theorem entire : Differentiable ℂ canonical := clock_entire (Ultrafilter.of_le _) 0

theorem correct (hl : (L : Filter ℕ) ≤ atTop) (m : ℕ) (x : ℂ) :
    clock L m x = canonical (x-m) := by
  rw [same_profile hl]
  exact independent hl (Ultrafilter.of_le _) _ _

/-- Full locally uniform convergence with the prescribed phase origin.
No integer recentering or extraction of a subsequence is necessary. -/
theorem converges : TendstoLocallyUniformly picture canonical atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  apply Filter.mem_iff_ultrafilter.mpr
  intro L hl
  have hh := clock_convergence hl
  rw [show clock L 0 = canonical from funext (fun z =>
    independent hl (Ultrafilter.of_le _) z 0)] at hh
  exact Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hh K hK) ε hε

theorem recurrence (x : ℂ) : canonical (x+1) = Qzero (canonical x) :=
  functional (Ultrafilter.of_le _) x 0

theorem unique_shift (z : ℂ) (hz : ∀ x, canonical (x+z) = canonical x) : z = 0 := by
  have hh : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact (TransitAlignment.unique_translation hh hh).unique hz (fun x => by rw [add_zero])

end LeanLibrary.TransitOrigin
