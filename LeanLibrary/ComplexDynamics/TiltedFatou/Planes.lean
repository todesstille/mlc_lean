module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Core

/-! The same normalization on every admissible tilted half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem reaches_core (hf : f ∈ baseClass) (he : Direction e)
    (hz : z ∈ Golusin.half e 12.5) (n : ℕ) :
    z.re + 6*n ≤ ((F f)^[n] z).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : 12.5 < ((F f)^[n] z * conj e).re := (half_maps hf he).iterate n hz
    rw [iterate_succ_apply']
    push_cast
    linarith [(ExteriorStep.advance hf he hu.le).2.1]

theorem half_absorbed (hf : f ∈ baseClass) (he : Direction e) :
    Absorbed (F f) (Golusin.half e 12.5) core := by
  obtain ⟨ha,hi⟩ := half_univalent hf he
  refine ⟨half_open e 12.5,ha,hi,half_maps hf he,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ((27-z.re)/6)
  exact ⟨n,show 27 < ((F f)^[n] z).re by linarith [reaches_core hf he hz n]⟩

theorem half_abel (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) (he : Direction e) :
    IsAbelFatouCoordOn (F f) (coord f Φ) (Golusin.half e 12.5) :=
  (continue_abel (old_abel hf hc) (half_absorbed hf he)).1

theorem coord_agrees (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (hz : 27 ≤ z.re) : coord f Φ z = Φ (-4 / z) := by
  have hh : (F f)^[1] z ∈ core := core_entry hf hz
  rw [coord, backward_compatible (old_abel hf hc) z 1 hh, iterate_one, old, F, undo,
    hc.abel.map_apply (hc.contains (petal_mem hz))]
  simp

theorem coord_marked (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) :
    coord f Φ 27 = 1 :=
  (coord_agrees hf hc (by norm_num : 27 ≤ (27:ℂ).re)).trans hc.normalized

theorem deep_estimate (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : 23.38 ≤ (z * conj e).re) :
    Golusin.derivativeBound (coord f Φ) (F f) z (-Real.log (1-0.43^2)) := by
  have h := half_abel hf hc he
  exact half_fatou_estimate hf he h.analyticOnNhd h.injOn (fun _ hz => h.map_apply hz) hz

end LeanLibrary.TiltedFatou
