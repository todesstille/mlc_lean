module

public import LeanLibrary.ComplexDynamics.DelayedRayTargets.Inverse

/-! DelayedRayTargets — Delay. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DelayedRayTargets



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

theorem hits_forward (h : Hits c p M V z m y) (k : ℕ) :
    Hits c p M V z (m+k) ((quadraticMap c)^[k] y) := by
  filter_upwards [h] with n hn
  rw [show m+k+n*p = k+(m+n*p) by omega,iterate_add_apply,hn]

theorem later (h : ExteriorChart c G) (hx : 0 < x.re) (hk : k ≤ m+l*p)
    (hz : Hits c p M V (z-l*M) (m+l*p-k) (point G (retreat k i x))) :
    Hits c p M V z m (point G x) := by
  have hh := hits_forward hz k
  rw [Nat.sub_add_cancel hk,forward h hx,← shifts,sub_add_cancel] at hh
  exact hh

theorem earlier (h : ExteriorChart c G) (hx : 0 < x.re) (hk : k ≤ m+l*p)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hz : Hits c p M V z m (point G x)) :
    ∃ i : ℤ, Hits c p M V (z-l*M) (m+l*p-k) (point G (retreat k i x)) := by
  have hh : Hits c p M V (z-l*M) (m+l*p) (point G x) := by
    rwa [← shifts,sub_add_cancel]
  obtain ⟨r,hr⟩ := finite_test hv hm
  obtain ⟨n,hn⟩ := (retreat_more (log_positive hm hv.expands) (z-l*M) r).exists
  rw [hr _ n _ _ hn,show m+l*p+n*p = k+(m+l*p-k+n*p) by omega,iterate_add_apply] at hh
  obtain ⟨i,hi⟩ := backwards h hx hh
  exact ⟨i,(hr _ n _ _ hn).mpr hi⟩

/-- A window can be arbitrarily wide when the hitting time is moved
back far enough. The input need only be convex and open. -/
theorem target (h : ExteriorChart c G) (hc : c ∈ filled c) (ho : IsOpen U)
    (hv : Convex ℝ U) (hne : U.Nonempty) (hp : U ⊆ OrderedExteriorLift.half)
    (hw : ∀ z ∈ U, ∀ w ∈ U, |z.im-w.im| < (2:ℝ)^k) (i : ℤ) :
    Target c U (point G ∘ retreat k i) := by
  refine ⟨ho,hv.isSimplyConnected hne,fun z hz =>
    (point_analytic h (positive (hp hz) k i)).comp (analytic ..),
    fun z hz w hw' => univalent h (hp hz) (hp hw') (hw z hz w hw'),?_⟩
  intro z hz n he
  rw [comp_apply] at he
  exact outside_iff.mp (exterior h (positive (hp hz) k i))
    (he.symm ▸ (filled_iter_iff c c n).mpr hc)

theorem shifted (D : ℂ → ℂ) (l : ℕ) (h : ExteriorChart c G) (hp : U ⊆ OrderedExteriorLift.half)
    (hk : k ≤ m+l*p)
    (hd : Sheet c p M V U (point G ∘ retreat k i) (m+l*p-k) D) :
    Sheet c p M V U (point G) m (fun w => D w+l*M) := by
  refine ⟨fun _ hw => (hd.analytic _ hw).add analyticAt_const,?_⟩
  intro w hw
  apply later h (hp hw) hk (i:=i)
  rw [add_sub_cancel_right]
  exact hd.hit w hw

end LeanLibrary.DelayedRayTargets
