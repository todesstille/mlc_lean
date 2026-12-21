module

public import LeanLibrary.ComplexDynamics.EscapePaths.Coefficient

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {m : ℕ} {v c e : ℂ} {F X Y Z x : ℂ → ℂ}

/-- Transfer the degree m coefficient backwards through one lifted step.
Divided differences also handle points where the lifted and original marks coincide. -/
theorem coeff_step (hv : v ≠ 0) (hF : AnalyticAt ℂ F (x v)) (hd : deriv F (x v) ≠ 0)
    (hx : ContinuousAt x v) (hX : ContinuousAt X v) (hZ : ContinuousAt Z v)
    (hXv : X v = x v) (hZv : Z v = v)
    (he : ∀ᶠ u in 𝓝 v, Y u = Z u * F (X u))
    (hY : Coeff v m (fun u => Y u - u * F (x u)) c)
    (h0 : Coeff v m (fun u => Z u - u) e) :
    ∃ b, Coeff v m (fun u => X u - x u) b ∧
      c = v * deriv F (x v) * b + F (x v) * e := by
  have hn := mul_ne_zero hv hd
  refine ⟨(c - F (x v) * e) / (v * deriv F (x v)),?_,by rw [mul_div_cancel₀ _ hn]; ring⟩
  have hX' := hX.tendsto
  rw [hXv] at hX'
  have hZ' := hZ.tendsto
  rw [hZv] at hZ'
  have hs := CollarExtension.slope_limit hx.tendsto hX' hF hF
  rw [dslope_same] at hs
  have ht := ((hZ'.mul hs).mono_left (nhdsWithin_le_nhds (s := ({v}ᶜ : Set ℂ))))
  unfold Coeff at *
  apply ((hY.sub (((hF.continuousAt.comp hx).tendsto.mono_left
    nhdsWithin_le_nhds).mul h0)).div ht hn).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, ht.eventually (eventually_ne_nhds hn)]
    with u hu hu'
  change (Z u * dslope F (x u) (X u)) ≠ 0 at hu'
  change ((Y u - u * F (x u)) / (u-v)^m - F (x u) * ((Z u - u)/(u-v)^m)) /
    (Z u * dslope F (x u) (X u)) = _
  rw [hu,div_eq_iff hu']
  have hh := sub_smul_dslope F (x u) (X u)
  rw [smul_eq_mul] at hh
  rw [show F (X u) = (X u - x u) * dslope F (x u) (X u) + F (x u) from
    (eq_sub_iff_add_eq.mp hh).symm]
  ring

end LeanLibrary.EscapePaths
