module

public import LeanLibrary.ComplexDynamics.ReturnOrder.Singularity

/-! Factor the descended chart by an integral power of the model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnOrder

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable {Q : Label → ℂ → ℂ}

theorem power (hm : MeromorphicAt f 0) (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0) :
    ∃ (n : ℤ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 ∧ G 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), f z = z^n * G z := by
  obtain ⟨m,h,ha,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hm
  have hh : ¬ ∀ᶠ z in 𝓝 (0:ℂ), h z = 0 := by
    intro ht
    obtain ⟨z,hz,hz',hh'⟩ := (hn.and (he.and (eventually_nhdsWithin_of_eventually_nhds ht))).exists
    exact hz (by rw [hz',hh',smul_zero])
  obtain ⟨k,G,hG,h0,ht⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hh
  refine ⟨m + k,G,hG,h0,?_⟩
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds ht,self_mem_nhdsWithin] with z hz ht' hn'
  rw [hz,ht',sub_zero,smul_eq_mul,smul_eq_mul,zpow_add₀ (show z ≠ 0 from hn'),
    zpow_natCast,mul_assoc]

theorem model_power (a : Atlas s Q) :
    ∃ (n : ℤ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 ∧ G 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), descend s Q z = model z ^ n * G z := by
  have hm := meromorphic collar_open collar_zero a.analytic a.inj
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), descend s Q z ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (collar_open.mem_nhds collar_zero),
      self_mem_nhdsWithin] with z hz hz' using a.ne ⟨hz,hz'⟩
  obtain ⟨n,G,hG,h0,he⟩ := power hm hn
  let p (z : ℂ) := (1+z)^2
  have hp : AnalyticAt ℂ p 0 := (analyticAt_const.add analyticAt_id).pow 2
  have hp' : p 0 ≠ 0 := by simp [p]
  refine ⟨n,fun z => G z / (p z)^n,hG.div (hp.zpow hp') (zpow_ne_zero n hp'),
    div_ne_zero h0 (zpow_ne_zero n hp'),?_⟩
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds (hp.continuousAt.eventually_ne hp')]
    with z hz ht
  rw [hz,show model z = z * p z from rfl,mul_zpow,mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero n ht)]

end LeanLibrary.ReturnOrder
