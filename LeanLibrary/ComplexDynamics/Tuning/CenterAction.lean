module

public import LeanLibrary.ComplexDynamics.Tuning.LimitAction

/-! The free product law in center coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.BoundaryExtension LeanLibrary.ParabolicRoots
open LeanLibrary.CenterRootBijection LeanLibrary.FiniteExceptions
open BoundaryCenters

namespace Root

variable {P Q : Root} {D : Set ℂ} {F : ℂ → ℂ}

theorem center_exists (P : Root) : ∃! c : centers, CenterRoot c P.point := by
  obtain ⟨D,hD,_⟩ := unique_root_component P.parabolic
  obtain ⟨c,hc,hr⟩ := center_of_root (n := P.time)
    (show P.point ∈ exceptionSet P.time from ⟨_,D,dvd_refl _,hD⟩)
  exact ⟨⟨c,_,P.positive,hc⟩,hr,fun d hd => Subtype.ext (same_root_center hd hr)⟩

/-- The bijection uses the exact period of zero. -/
def center : Root ≃ centers := by
  let f (P : Root) := P.center_exists.choose
  have he (P : Root) : CenterRoot (f P) P.point := P.center_exists.choose_spec.1
  apply Equiv.ofBijective f
  constructor
  · intro P Q h
    have hp := he P
    rw [h] at hp
    exact point_injective (same_center_root hp (he Q))
  intro c
  obtain ⟨n,hn,hc⟩ := c.property
  obtain ⟨r,_,hr⟩ := root_exists_for_center (a := c) hn hc (fun _ => center_locus)
  obtain ⟨m,D,ht,hi,hm⟩ := hr
  let R : Root := ⟨r,m,hm.2.2⟩
  exact ⟨R,Subtype.ext (same_root_center (he R) ⟨_,D,ht,hi,hm⟩)⟩

theorem center_spec (P : Root) : CenterRoot (center P) P.point :=
  P.center_exists.choose_spec.1

theorem center_time (P : Root) : minimalPeriod (quadraticMap (center P)) 0 = P.time := by
  obtain ⟨n,D,he,_,hD⟩ := center_spec P
  exact he.trans (order_unique hD.2.2 P.parabolic)

theorem center_value (hr : IsRoot P.time D P.point) (hf : DiskChart P.time D F) :
    (center P : ℂ) = F 0 := by
  have hz : (0 : ℂ) ∈ disk := by simp [disk]
  have hc := hf.inside.backward hz
  have ht := (critical_center P.positive (hf.inside.locus_subset hc)
    (fun _ hu => mu_eq hu)).mp (hf.inside.right hz)
  exact same_root_center (center_spec P) ⟨_,D,ht,hc,hr⟩

theorem center_action (P Q : Root) (x : ℂ) :
    P.Acts x (center Q) ↔ x = (center (P.tune Q) : ℂ) := by
  obtain ⟨D,hD,_⟩ := unique_root_component Q.parabolic
  obtain ⟨K,hK,_⟩ := unique_root_component (P.tune Q).parabolic
  obtain ⟨F,hF⟩ := uniformization_closed hK.1
  obtain ⟨G,hG⟩ := uniformization_closed hD.1
  rw [center_value (P := Q) hD hG,center_value (P := P.tune Q) hK hF]
  exact chart_action hD hK hF hG (by simp [closedDisk])

end Root

namespace BoundaryCenters

open Root

/-- Multiplication here is the tuning operation. -/
scoped instance : Monoid centers := center.symm.monoid

def freeCenters : FreeMonoid {P : Root // P.Atom} ≃* centers :=
  freeTuning.trans center.symm.mulEquiv.symm

/-- The transported operation agrees with the unique inverse straightening
at every center, including the trivial outer factor. -/
theorem center_product (c d : centers) (x : ℂ) :
    (center.symm c).Acts x d ↔ x = (↑(c * d) : ℂ) := by
  have he := center_action (center.symm c) (center.symm d) x
  rw [center.apply_symm_apply] at he
  exact he

theorem center_period_product (c d : centers) :
    minimalPeriod (quadraticMap (↑(c * d) : ℂ)) 0 =
      minimalPeriod (quadraticMap c) 0 * minimalPeriod (quadraticMap d) 0 := by
  have hp (a : centers) : minimalPeriod (quadraticMap a) 0 = (center.symm a).time := by
    simpa using center_time (center.symm a)
  rw [hp,hp,hp,show c*d = center ((center.symm c).tune (center.symm d)) from rfl,
    center.symm_apply_apply]
  exact tune_time (center.symm c) (center.symm d)

theorem center_unit : (↑(1 : centers) : ℂ) = 0 := by
  have ht := center_time cusp
  have hh := isPeriodicPt_minimalPeriod (quadraticMap (center cusp)) 0
  rw [ht,show cusp.time = 1 from rfl] at hh
  change (center cusp : ℂ) = 0
  simpa [IsPeriodicPt,IsFixedPt,quadraticMap_def] using hh

end BoundaryCenters

end LeanLibrary.Tuning
