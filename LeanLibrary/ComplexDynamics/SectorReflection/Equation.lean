module

public import LeanLibrary.ComplexDynamics.SectorReflection.Defs

public section

namespace LeanLibrary.SectorReflection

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
open scoped ComplexConjugate

theorem normal_equation {h φ : ℂ → ℂ} (he : EqOn (h ∘ φ) model domainV)
    (hv : MapsTo (fun z : ℂ => conj z) domainV domainV)
    (hm : ∀ z : ℂ, conj (model z) = model (conj z)) :
    EqOn (mirror h ∘ mirror φ) model domainV := by
  -- BEGIN PROOF
  intro z hz
  have hh : h (φ (conj z)) = model (conj z) := he (hv hz)
  simp only [Function.comp_apply, mirror, Complex.conj_conj, hh, hm]
  -- END PROOF

end LeanLibrary.SectorReflection
