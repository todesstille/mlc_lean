module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Involution
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Zero
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Norm
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Holomorphic
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Slope
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Variation
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Taylor
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Numerator
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Identity
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Divide
public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Stay

public section
noncomputable section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

variable {h : ℂ → ℂ} {z : ℂ}

theorem coeff_ne (hh : h ∈ baseClass) : coeff h ≠ 0 :=
  (transit_nonzero hh one_ne_zero).1

theorem transit_involution (hh : h ∈ baseClass) (z : ℂ) : transit h (transit h z) = z :=
  invert_twice (coeff_ne hh) z

theorem infinity_error (hh : h ∈ baseClass) (hz : ‖z‖ ≤ radius) (hn : z ≠ 0) :
    h z ≠ 0 ∧ ‖transit h (h z) - transit h z - 1‖ ≤ errInf * ‖z‖ := by
  obtain ⟨hl,hu⟩ := coefficient_bounds hh
  obtain ⟨hv,hs⟩ := slope_close hh hz
  have ht := slope_remainder hh hz (fun _ hw => origin_variation hh hz hw)
  have he := error_numerator hu hv ht
  have hs' : slopeMap h z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨nonzero_image hh hn hs,?_⟩
  rw [← slope_product (base_data hh) z]
  unfold transit
  rw [error_identity (coeff_ne hh) hn hs']
  exact error_divide hl hn hs he

end LeanLibrary.ParabolicInfinity
