module

public import LeanLibrary.ComplexDynamics.Tuning.RootTransfer

/-! Excluding all attracting fixed points of the return outside the target cardioid. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.BoundaryExtension LeanLibrary.CardioidPortrait
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.ReturnFilledSet LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnLocus LeanLibrary.CanonicalRays

variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Bornology LeanLibrary.FixedPairUniqueness

variable {B : ℝ}

def NoAttractor (n : ℕ) (c : ℂ) : Prop :=
  ∀ z, (quadraticMap c)^[n] z = z → 1 ≤ ‖value n (c,z)‖

/-- An attracting point of the full return would put the straightened
parameter in the cardioid, even when its physical period divides the return. -/
theorem StraightensTo.no_attractor (h : StraightensTo α β m w c d) (hw : WakeData α β m w)
    (hd : d ∉ closure mainCardioid) : NoAttractor (m+1) c := by
  have hn : c ≠ w := fun he => hd (closed_cardioid_image.subset
    ⟨1,by simp [closedDisk],at_cusp.trans (h.cusp.mpr he).symm⟩)
  obtain ⟨_,hc,_,_,D,_,M,H,hH⟩ := h.resolve_left fun he => hn he.1
  rw [← M.thick.exactSet] at hH
  have ho := (((return_locus_iff hw).mp hc).resolve_left hn).1
  have ht := (M.tests hw ho).1.mp hc
  rw [← M.thick.exactSet] at ht
  have hi : MapsTo ((quadraticMap c)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D)
      (staysIn ((quadraticMap c)^[m+1]) D) := image_subset_iff.mp M.filled_set.2.2.1.onto.subset
  intro z hz
  by_contra! hlt
  let p := minimalPeriod (quadraticMap c) z
  have hp : 0 < p := IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos m) hz
  obtain ⟨q,hq⟩ : p ∣ m+1 := IsPeriodicPt.minimalPeriod_dvd hz
  have hq' : 0 < q := Nat.pos_of_ne_zero (by intro h'; rw [h',mul_zero] at hq; omega)
  have he (y) (hy : (quadraticMap c)^[p] y = y) :
      value (m+1) (c,y) = value p (c,y) ^ q := by
    unfold value
    rw [hq,iterate_mul]
    exact (HasDerivAt.iterate y (((differentiable_quadraticMap c).iterate p) y).hasDerivAt hy q).deriv
  rw [he z iterate_minimalPeriod,norm_pow] at hlt
  have ha : Attracts p c z := ⟨hp,rfl,lt_of_pow_lt_pow_left₀ q zero_le_one (by rwa [one_pow])⟩
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (basin_data ha).1
  let y := (quadraticMap c)^[j] z
  have hy : (quadraticMap c)^[p] y = y :=
    (IsPeriodicPt.apply_iterate (show IsPeriodicPt _ p z from iterate_minimalPeriod) j).eq
  have hm : y ∈ staysIn ((quadraticMap c)^[m+1]) D := by
    have ht' : Tendsto (fun i : ℕ => q*i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hq') tendsto_id
    apply M.filled_set.1.isClosed.mem_of_tendsto (hj'.comp ht')
    refine Eventually.of_forall fun i => ?_
    have he' := hi.iterate i ht
    rw [← iterate_mul,hq,mul_assoc] at he'
    simpa only [comp_apply,hq,← iterate_mul] using he'
  have hf : (quadraticMap c)^[m+1] y = y := by
    rw [hq,iterate_mul]
    exact (IsFixedPt.iterate hy q).eq
  have hl : ‖value (m+1) (c,y)‖ ≤ 1 := by
    rw [he y hy,← same_value ha ⟨j,Finset.mem_range.mp hj,rfl⟩,norm_pow]
    exact hlt.le
  exact hd (closed_cardioid_image.subset ⟨_,mem_closedBall_zero_iff.mpr hl,
    (fixed_parameter M.restriction.1.1 hH hm hf rfl hl).2.symm⟩)

end LeanLibrary.Tuning
