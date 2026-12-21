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

theorem normalize_mirror {φ : ℂ → ℂ} (hp : IsNormalizer φ)
    (hv : MapsTo (fun z : ℂ => conj z) domainV domainV)
    (hd : ∀ z d : ℂ, HasDerivAt φ d z → HasDerivAt (mirror φ) (conj d) (conj z)) :
    IsNormalizer (mirror φ) := by
  -- BEGIN PROOF
  have hdiff (z : ℂ) (hz : z ∈ domainV) : DifferentiableAt ℂ φ z :=
    hp.differentiableOn.differentiableAt (domain_open.mem_nhds hz)
  refine ⟨?_, ?_, by simp [mirror, hp.map_zero], ?_⟩
  · intro z hz
    have hc := hd _ _ (hdiff (conj z) (hv hz)).hasDerivAt
    rw [conj_conj] at hc
    exact hc.differentiableAt.differentiableWithinAt
  · intro z hz w hw he
    have he' : φ (conj z) = φ (conj w) := by
      simpa only [mirror, conj_conj] using congrArg (fun t : ℂ => conj t) he
    have hzw := hp.injOn (hv hz) (hv hw) he'
    simpa only [conj_conj] using congrArg (fun t : ℂ => conj t) hzw
  · have hzero : (0 : ℂ) ∈ domainV := by simp [domainV]
    simpa only [map_zero, hp.deriv_zero, map_one] using (hd 0 _ (hdiff 0 hzero).hasDerivAt).deriv
  -- END PROOF

end LeanLibrary.SectorReflection
