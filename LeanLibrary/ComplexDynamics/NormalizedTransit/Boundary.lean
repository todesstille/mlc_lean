module

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Ends

/-! The transport identity holds as germs, even on the two boundary lines. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizedTransit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem vertical (hw : w ∈ band B) : ∃ᶠ z in 𝓝[≠] w, z ∈ band B := by
  let L : ℝ → ℂ := fun u => w + u*I
  have ht : Tendsto L (𝓝[>] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous L := by unfold L; fun_prop
      simpa [L] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he => (mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt (show 0 < u from hu)))
        I_ne_zero) (add_eq_left.mp he)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards with u
  simpa [L,band,target] using hw

variable (d : Transport f Z a t Y U N n B ε) (q : Long f a D N X Y)

include d in
theorem Transport.iterate_analytic (hw : w ∈ band B) {i : ℕ} (hi : i ≤ n) :
    AnalyticAt ℂ ((twist f (turn a))^[i]) (U w) := by
  induction i with
  | zero => exact analyticAt_id
  | succ i ih =>
    have hl := (d.tracks w hw i (Nat.le_of_succ_le hi)).trans_le d.accuracy
    have hx := d.model.safe _ (nat_target hw.1 i)
    have ha := hx.analytic d.base _ (rotated hx d.angle hl)
    have hg : AnalyticAt ℂ (twist f (turn a)) ((twist f (turn a))^[i] (U w)) :=
      ha.comp (f := fun z => turn a * z) (analyticAt_const.mul analyticAt_id)
    rw [iterate_succ']
    exact hg.comp (ih (Nat.le_of_succ_le hi))

include d q in
theorem Transport.germ (hw : w ∈ band B) :
    ((twist f (turn a))^[n] ∘ U) =ᶠ[𝓝 w] fun z => Y (t+z) := by
  have hf := (d.iterate_analytic hw le_rfl).comp (d.analytic _ hw)
  have hg : AnalyticAt ℂ (fun z => Y (t+z)) w :=
    (q.analytic _ (d.inside _ hw)).comp (f := fun z => t+z) (analyticAt_const.add analyticAt_id)
  exact (hf.frequently_eq_iff_eventually_eq hg).mp
    ((vertical hw).mono fun _ hz => d.image _ hz)

include d q in
theorem Transport.regular (hw : w ∈ band B) : deriv U w ≠ 0 := by
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (d.analytic _ hw)).mp
  have hm : ∀ᶠ z : ℂ in 𝓝 w, t+z ∈ wide N :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      ((wide_open N).mem_nhds (d.inside _ hw))
  obtain ⟨S,hS,hp⟩ := eventually_iff_exists_mem.mp ((d.germ q hw).and hm)
  refine ⟨S,hS,?_⟩
  intro z hz y hy he
  apply add_left_cancel (a := t)
  apply q.univalent (hp z hz).2 (hp y hy).2
  exact (hp z hz).1.symm.trans ((congrArg ((twist f (turn a))^[n]) he).trans (hp y hy).1)

end LeanLibrary.NormalizedTransit
