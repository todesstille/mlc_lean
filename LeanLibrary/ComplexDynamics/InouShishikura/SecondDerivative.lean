module

public import LeanLibrary.ComplexDynamics.InouShishikura.Geometry
public import LeanLibrary.ComplexDynamics.InouShishikura.Jets
public import LeanLibrary.ComplexDynamics.InouShishikura.Normalized
public import LeanLibrary.ComplexDynamics.InouShishikura.Recover
public import LeanLibrary.ComplexDynamics.InouShishikura.Transfer

/-!
# Cheraghi–Shishikura, Lemma 3.10(b)

Reference: D. Cheraghi and M. Shishikura, *Satellite renormalization of
quadratic polynomials*, https://arxiv.org/abs/1509.07843, Lemma 3.10(b).
The disk estimate below is a proposed strengthening.
The five local proof obligations are tracked independently.
-/

public section

open Filter
open scoped Topology

namespace LeanLibrary.InouShishikura

/-- Target disk for the second derivative. The planned proof applies
Bieberbach to `F(z) = -φ(m(z))/2`, where `m(z) = -2z/(1+z/2)^2`.
On the unit disk, `h(-2 F(z)) = model(m(z))`. -/
theorem secondDeriv_disk (h : ℂ → ℂ) (hh : h ∈ analyticClass) :
    ‖deriv (deriv h) 0 - 5‖ ≤ 2 := by
  obtain ⟨φ, hφ, hcomp⟩ := hh
  obtain ⟨hd, hi, hm⟩ := diskParam_geometry
  obtain ⟨hz, hdz, hH, hH1, hH2⟩ := diskParam_jets
  obtain ⟨hG0, hG, hG1, hG2⟩ := normalized_bound hφ hd hi hm hz hdz
  have he : h ∘ (φ ∘ diskParam) =ᶠ[𝓝 0] model ∘ diskParam := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hzb
    exact hcomp (hm hzb)
  obtain ⟨ha, ha1⟩ := recover_outer hG hG0 hG1 hH hH1 he
  exact transfer_second ha ha1 hG hG0 hG1 hG2 hH2 he

/-- The two bounds of Lemma 3.10(b), with the ordinary iterated derivative
and the function argument explicit for applications to families. -/
theorem lemma_3_10 (h : ℂ → ℂ) (hh : h ∈ analyticClass) :
    2 ≤ ‖deriv (deriv h) 0‖ ∧ ‖deriv (deriv h) 0‖ ≤ 7 := by
  have hd := secondDeriv_disk h hh
  have lo := norm_sub_norm_le (5 : ℂ) (deriv (deriv h) 0)
  have hi := norm_sub_norm_le (deriv (deriv h) 0) (5 : ℂ)
  rw [norm_sub_rev] at lo
  norm_num [Complex.norm_ofNat] at lo hi
  constructor <;> linarith

end LeanLibrary.InouShishikura
