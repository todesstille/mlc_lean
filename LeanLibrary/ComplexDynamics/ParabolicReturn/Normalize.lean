module

public import LeanLibrary.ComplexDynamics.ReturnOrder.Result

/-! Normalize both chart diagrams by the derivative at the filled puncture. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

/-- The factor left free by the additive normalization of the repelling coordinate. -/
def multiplier (s : ℂ) (Q : Label → ℂ → ℂ) := deriv (filled s Q) 0

def chart (s : ℂ) (Q : Label → ℂ → ℂ) (z : ℂ) := filled s Q z / multiplier s Q

def restriction (φ : ℂ → ℂ) := model ∘ invFunOn φ collar

structure Normalized (φ : ℂ → ℂ) : Prop extends IsNormalizer φ where
  analytic : AnalyticOnNhd ℂ φ collar
  injective : InjOn φ collar

variable {Q : Label → ℂ → ℂ}

theorem domain_sub : domainV ⊆ collar := subset_closure.trans contains

theorem normalized (a : Atlas s Q) (hp : Positive s Q) : Normalized (chart s Q) := by
  obtain ⟨ha,hi,hn⟩ := extension a hp
  have hc : AnalyticOnNhd ℂ (chart s Q) collar := fun _ hz => (ha _ hz).div_const
  have hj : InjOn (chart s Q) collar := fun _ hx _ hy he => hi hx hy ((div_left_inj₀ hn).mp he)
  refine ⟨⟨hc.differentiableOn.mono domain_sub,hj.mono domain_sub,?_,?_⟩,hc,hj⟩
  · rw [chart,filled_zero,zero_div]
  · exact (((ha _ collar_zero).differentiableAt.hasDerivAt.div_const _).deriv).trans (div_self hn)

theorem Normalized.equation (h : Normalized φ) (hz : z ∈ collar) :
    restriction φ (φ z) = model z := by
  rw [restriction,comp_apply,h.injective.leftInvOn_invFunOn hz]

theorem Normalized.represents (h : Normalized φ) : Represents (restriction φ) φ :=
  ⟨h.toIsNormalizer,fun _ hz => h.equation (domain_sub hz)⟩

theorem Normalized.based (h : Normalized φ) : Based (restriction φ) (φ '' domainV) :=
  Or.inr ⟨φ,h.represents,rfl⟩

theorem Normalized.class_mem (h : Normalized φ) : restriction φ ∈ analyticClass :=
  ⟨φ,h.toIsNormalizer,h.represents.equation⟩

theorem Normalized.fixed (h : Normalized φ) :
    restriction φ 0 = 0 ∧ deriv (restriction φ) 0 = 1 := by
  have hz : (0:ℂ) ∈ domainV := mem_insert _ _
  have he := (analytic_model h.represents hz).2
  have hh := h.equation collar_zero
  rw [h.map_zero,h.deriv_zero] at he
  rw [h.map_zero] at hh
  exact ⟨by simpa [model] using hh,by simpa using he⟩

end LeanLibrary.ParabolicReturn
