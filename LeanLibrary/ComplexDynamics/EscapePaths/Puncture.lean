module

public import LeanLibrary.ComplexDynamics.EscapePaths.Shorten

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

theorem NoPuncture.component (h : NoPuncture D) (o : IsOpen D) (p : ℂ) :
    NoPuncture (connectedComponentIn D p) := by
  intro z hz
  have hd := h z (mem_of_superset hz (connectedComponentIn_subset _ _))
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp o z hd
  obtain ⟨w,hw,hc⟩ := (((isOpen_ball.eventually_mem
    (mem_ball_self (x := z) hr)).filter_mono (nhdsWithin_le_nhds (s := ({z}ᶜ : Set ℂ)))).and
      (eventually_mem_set.mpr hz)).exists
  rw [connectedComponentIn_eq hc]
  exact isPreconnected_ball.subset_connectedComponentIn hw hB (mem_ball_self hr)

theorem region_no_puncture : NoPuncture region := by
  intro z hz
  let K := ExteriorLogarithm.filled (1/4)
  have hc : IsCompact K := by
    apply Polynomial.isCompact_filledJuliaSet
    simp
  have hh : ∀ᶠ u in 𝓝[≠] z, trace u ∈ K :=
    (eventually_mem_set.mpr hz).mono fun _ hu => stays_filled hu
  have hk : trace z ∈ K := hc.isClosed.mem_of_tendsto continuous_trace.continuousWithinAt hh
  have hf : ∀ᶠ u in 𝓝 z, trace u ∈ K := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with u hu
    by_cases hn : u = z
    · exact hn.symm ▸ hk
    exact hu hn
  rcases (LavaursFibers.first_entire z (mem_univ _)).eventually_constant_or_nhds_le_map_nhds
    with he|ho
  · obtain ⟨u,hu,hu'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and (eventually_mem_set.mpr hz)).exists
    exact (show trace z ∈ basin from hu ▸ (show trace u ∈ basin from hu'))
  · change trace z ∈ basin
    rw [← interior_basin,mem_interior_iff_mem_nhds]
    exact ho (mem_map.mpr hf)

theorem projected_no_puncture : NoPuncture projected := by
  intro z hz
  by_cases hn : z = 0
  · exact Or.inl hn
  obtain ⟨w,rfl⟩ : ∃ w, turn w = z := ⟨_,projects hn⟩
  have hD := (turn_jet.1 w (mem_univ _)).hasStrictDerivAt
  have hd : deriv turn w ≠ 0 := by rw [(turn_deriv w).deriv]; exact mul_ne_zero kappa_size.2.2 hn
  have hw : w ∈ region := by
    apply region_no_puncture
    filter_upwards [((turn_deriv w).continuousAt.eventually (eventually_nhdsWithin_iff.mp
      (eventually_mem_set.mpr hz))).filter_mono nhdsWithin_le_nhds,
      (hD.eventually_left_inverse hd).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with u hu he hne
    have hh : turn u ≠ turn w := fun h =>
      hne (he.symm.trans ((congrArg _ h).trans (hD.eventually_left_inverse hd).self_of_nhds))
    rcases hu hh with h|⟨t,ht,ht'⟩
    · exact (Complex.exp_ne_zero _ h).elim
    exact (deck ht ht'.symm).1
  exact Or.inr (mem_image_of_mem _ hw)

theorem first_no_puncture : NoPuncture firstDomain :=
  projected_no_puncture.component projected_open _

end LeanLibrary.EscapePaths
