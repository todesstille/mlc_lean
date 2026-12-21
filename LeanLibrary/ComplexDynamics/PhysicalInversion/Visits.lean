module

public import LeanLibrary.ComplexDynamics.ModelSquareSum.Result

/-! Holomorphic physical inverse branches up to the exact first-exit time. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalInversion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

/-- Only the part of the straightening equation used before exit. -/
def Before (c e : ℂ) (N : ℕ) (Φ : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) :=
  ∀ z ∈ side G, quadraticMap e z ∈ side G →
    (quadraticMap c)^[N] (Φ.symm z) = Φ.symm (quadraticMap e z)

theorem travel (h : ExteriorChart e G) (hg : Before c e N Φ G)
    (hz : (quadraticMap e)^[m] z ∈ cell G) :
    (quadraticMap c)^[N*m] (Φ.symm z) = Φ.symm ((quadraticMap e)^[m] z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hp := prior h hz (Nat.zero_lt_succ m)
    rw [Nat.mul_succ,iterate_add_apply,hg z hp.1 hp.2,iterate_succ_apply]
    rw [iterate_succ_apply] at hz
    exact ih hz

theorem representatives (hv : Linear f x a u v) (hV : Linear g y b U V)
    (hxy : Φ x = y) (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L)
    (hm : Complex.exp M = b) (z : ℂ) :
    ∀ᶠ n in atTop, representative L v n (A z) = Φ.symm (representative M V n z) := by
  have hh := log_positive hm hV.expands
  have ht := Φ.symm.continuous.continuousAt.tendsto.comp
    (hV.inverse.continuousAt.tendsto.comp (exp_left hh z))
  rw [hV.center,← hxy,Φ.symm_apply_apply] at ht
  obtain ⟨r,hr⟩ := ha.first
  filter_upwards [retreat_more hh z r,ht.eventually hv.regular.left] with n hn he
  rw [representative,← ha.forward.translate,hr _ hn]
  exact he

theorem hit (h : ExteriorChart e G) (hg : Before c e N Φ G)
    (hv : Linear f x a u v) (hV : Linear g y b U V)
    (hxy : Φ x = y) (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L)
    (hm : Complex.exp M = b) (hj : N*p = j)
    (i : Family e p M V G) (hz : z ∈ polygon) :
    Hits c j L v (A (branch i z)) (N*i.val.1) (Φ.symm (point G z)) := by
  unfold Hits
  filter_upwards [representatives hv hV hxy ha hm (branch i z),
    (sheet i).hit _ (in_slit hz)] with n he hn
  have hu : (quadraticMap e)^[i.val.1+n*p] (representative M V n (branch i z)) ∈ cell G :=
    ⟨z,hz,hn.symm⟩
  rw [he,show N*i.val.1+n*j = N*(i.val.1+n*p) by rw [← hj];ring,travel h hg hu,hn]

end LeanLibrary.PhysicalInversion
