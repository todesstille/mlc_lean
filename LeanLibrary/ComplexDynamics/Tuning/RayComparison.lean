module

public import LeanLibrary.ComplexDynamics.Tuning.PairedOrbit

/-! Comparison through a single landing ray with no uniform quasiconformal bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster
open LeanLibrary.PeriodicLanding LeanLibrary.RepellingDisk
variable {p q : ℕ} {a : ℂ} {Z U : ℕ → ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.JuliaExpansion

variable {A : ℂ} {δ : ℝ} {Y : ℕ → ℂ}
open LeanLibrary.HyperbolicComponents
variable {H : ℂ ≃ₜ ℂ} {l F G : ℂ → ℂ} {d b : ℂ}

/-- Qualitative comparison of physical and straightened multipliers.
The threshold depends on the physical return time and the tolerance,
but neither on access period nor distortion of the plane chart. -/
theorem ray_comparison (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {g G : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {c d x u v : ℂ} {q : ℕ},
      ExteriorChart c g → ExteriorChart d G → Surgery.PlaneQC H →
      MapsTo H (outside c) (outside d) →
      (∀ᶠ z in 𝓝 x, H ((quadraticMap c)^[p] z) = quadraticMap d (H z)) →
      (quadraticMap c)^[p] x = x → quadraticMap d (H x) = H x →
      1 < ‖value p (c,x)‖ → Real.log ‖value p (c,x)‖ < δ →
      1 < ‖deriv (quadraticMap d) (H x)‖ → Real.log ‖deriv (quadraticMap d) (H x)‖ < δ →
      0 < q → periodicDirection (p*q) u → Lands g u x →
      ‖v‖ = 1 → Tendsto (diskCoord G ∘ H ∘ dynRay g u) (𝓝[>] 0) (𝓝 v) →
      ∃ e : ℂ, Complex.exp e = deriv (quadraticMap d) (H x) / value p (c,x) ∧ ‖e‖ ≤ ε := by
  obtain ⟨δ,hδ,hs⟩ := slow_orbit hp (half_pos hε)
  obtain ⟨δ',hδ',hs'⟩ := slow_orbit one_pos (half_pos hε)
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro g G H c d x u v q h hd hH ho he hx hy ha ha' hb hb' hq hu hl hv hv'
  obtain ⟨r,hr,l,hL⟩ := log_disk hH x
  have hf := (differentiable_quadraticMap c).iterate p
  have hna := norm_pos_iff.mp (zero_lt_one.trans ha)
  have hnb := norm_pos_iff.mp (zero_lt_one.trans hb)
  obtain ⟨e,he',hi⟩ := log_increment hr hL (.of_forall fun z => (hf z).continuousAt)
    (hf x).hasDerivAt hx hna ((differentiable_quadraticMap d) _).hasDerivAt he hnb
  refine ⟨e,he',?_⟩
  have hxc := cycle_filled hp hx
  have hyd := cycle_filled one_pos (show IsPeriodicPt _ 1 (H x) from hy)
  obtain ⟨B,hB⟩ := disk_log_exists h.toExternalSeries hxc
  obtain ⟨F,hF⟩ := disk_log_exists hd.toExternalSeries hyd
  have hu' : Tendsto (diskCoord g ∘ dynRay g u) (𝓝[>] 0) (𝓝 u) := by
    have hh : Tendsto (radiusPoint u) (𝓝[>] 0) (𝓝 u) := by
      have hh' : Continuous (radiusPoint u) := by unfold radiusPoint; fun_prop
      simpa [radiusPoint] using (hh'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact hh.congr' (eventually_mem_nhdsWithin.mono fun _ ht =>
      ((inverse_on h).1 (ray_arg hu.1 ht).1).symm)
  have hout : MapsTo (dynRay g u) (Ioi 0) (outside c) :=
    fun _ ht => h.bijective.mapsTo (ray_arg hu.1 ht).1
  obtain ⟨R,hR⟩ := ray_offset h hd hxc hB hF hr hL hout (ho.comp hout)
    (ray_continuous_on h.toExternalSeries (fun _ ht => (ray_arg hu.1 ht).1)) hl hu.1 hv hu' hv'
  obtain ⟨T,ht,ht',h₁,h₂⟩ := paired_orbit hp hq h hx he hu hl
  let Z := dynRay g u ∘ T
  have hZ : Tendsto Z atTop (𝓝 x) := hl.comp ht'
  have hz (n : ℕ) : Z n ∈ outside c := hout (ht n)
  have hZ' : Tendsto Z atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.mpr ⟨hZ,
    .of_forall fun n e => outside_iff.mp (hz n) ((show Z n = x from e).symm ▸ hxc)⟩
  obtain ⟨C,hC⟩ := hs h hB hq hx ha (ha'.trans_le (min_le_left _ _)) hZ hz h₁ hu.1
    (hu'.comp ht')
  obtain ⟨C',hC'⟩ := hs' hd hF hq (by rwa [iterate_one]) hb
    (hb'.trans_le (min_le_right _ _)) ((H.continuous.tendsto x).comp hZ)
    (fun n => ho (hz n)) (by rw [one_mul]; exact h₂) hv (hv'.comp ht')
  have hm := orbit_log_mean (q := q) hx (hf x).hasDerivAt hna hi hZ'
    (by rw [← iterate_mul]; exact h₁)
  apply mean_estimate (R := R+C+C') hq hm
  filter_upwards [ht'.eventually hR,hC,hC'] with n hn hc hc'
  refine hn.trans ?_
  simp only [comp_apply,Z] at hc hc' ⊢
  linarith

end LeanLibrary.Tuning
