module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Cubic
public import LeanLibrary.ComplexDynamics.TwistedDomains.Small
public import LeanLibrary.ComplexDynamics.TwistedDomains.Preimage
public import LeanLibrary.ComplexDynamics.TwistedDomains.Transfer
public import LeanLibrary.ComplexDynamics.TwistedDomains.Explicit
public import LeanLibrary.ComplexDynamics.TwistedDomains.Size
public import LeanLibrary.ComplexDynamics.TwistedDomains.Strip
public import LeanLibrary.ComplexDynamics.TwistedDomains.Scaling
public import LeanLibrary.ComplexDynamics.TwistedDomains.Division
public import LeanLibrary.ComplexDynamics.TwistedDomains.Quadratic
public import LeanLibrary.ComplexDynamics.TwistedDomains.QuadraticCritical
public import LeanLibrary.ComplexDynamics.TwistedDomains.Critical
public import LeanLibrary.ComplexDynamics.TwistedDomains.Injective
public import LeanLibrary.ComplexDynamics.TwistedDomains.Domain

public section
noncomputable section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

variable {h φ : ℂ → ℂ} {a : ℂ}

theorem univalent_base (hh : h ∈ baseClass) : InjOn h (ball 0 (4/27)) := by
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨ψ,hψ,hf⟩
  · exact quadratic_injective.mono (ball_subset_ball (by norm_num))
  · have r : Represents h ψ := ⟨hψ,hf⟩
    exact inject_base (φ := ψ) cubic_injective
      (fun _ hw => preimage_model r (fun _ hz => disk_third hz) hw)

/-- Cheraghi–Shishikura 3.9(a,b), using only the bound on the imaginary part. -/
theorem lemma_3_9_ab (r : Represents h φ) (ha : a ∈ strip) :
    ball 0 ((2/9)/stretch) ⊆ twistedDomain φ (turn a) ∧
    InjOn (twist h (turn a)) (ball 0 ((4/27)/stretch)) ∧
    (4/27)/stretch ≤ ‖cp φ (turn a)‖ ∧ ‖cp φ (turn a)‖ ≤ (4/3)*stretch := by
  obtain ⟨hb,hn,hl,hu⟩ := turn_strip ha
  obtain ⟨x,hx,hx',he⟩ := source_parameter
  obtain ⟨h1,h2⟩ := critical_size r.normal hx hx' he
  have hh : h ∈ baseClass := Or.inr ⟨φ,r.normal,r.equation⟩
  exact ⟨twist_domain r (scale_ball hb hu),
    twist_injective hn (univalent_base hh) (scale_ball hb hu),
    scale_point hb hn hl hu h1 h2⟩

theorem lemma_3_9_c (ha : a ∈ strip) :
    InjOn (twist Qzero (turn a)) (ball 0 ((8/27)/stretch)) ∧
    (∀ z, deriv (twist Qzero (turn a)) z = 0 ↔ z = quadPoint (turn a)) ∧
    (8/27)/stretch ≤ ‖quadPoint (turn a)‖ ∧ ‖quadPoint (turn a)‖ ≤ (8/27)*stretch := by
  obtain ⟨hb,hn,hl,hu⟩ := turn_strip ha
  have hs : ‖(-8/27 : ℂ)‖ = 8/27 := by norm_num [norm_div]
  exact ⟨twist_injective hn quadratic_injective (scale_ball hb hu),
    quad_critical hn,scale_point hb hn hl hu hs.ge hs.le⟩

end LeanLibrary.TwistedDomains
