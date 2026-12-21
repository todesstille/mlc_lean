module

public import LeanLibrary.ComplexDynamics.RotationSheets.Bounded

/-! Every nontrivial satellite step determines a bounded logarithmic limb. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem not_cusp (hp : 0 < p) (hq : 1 < θ.den)
    (h : IsSatelliteRoot p S V θ c) : c ≠ 1/4 := by
  obtain ⟨hl,hn⟩ := SatelliteAttachment.unit_root hq (angle_order θ)
  obtain ⟨z,hz,he⟩ := (cycle_iff hp).mp h.2
  have hh := SatelliteRootData.neutral_realized hp hl hz he
  rintro rfl
  have hf : quadraticMap (1/4) (1/2) = 1/2 := by norm_num [quadraticMap]
  have hu := minimalPeriod_eq_one_iff_isFixedPt.mpr hf
  have hv : value 1 (1/4,1/2) = 1 := by rw [value,iterate_one,deriv_quadraticMap];ring
  have ht := SatelliteRootData.neutral_realized Nat.one_pos (norm_one (α := ℂ)) hu hv
  obtain rfl : p = 1 := hz.symm.trans ((ClosedComponents.same_minimal hh ht).trans hu)
  exact hn (he.symm.trans ((ClosedComponents.same_return_value hh ht).trans hv))

theorem wake_outside (hw : WakeData ξ η k c) (hn : c ≠ 1/4) :
    closedWake ξ η c ⊆ outside := by
  have hd := (wake_milnor_side hw).2
  have he : (1/4:ℂ) ∈ closure mainCardioid := by
    have h₀ : (1:ℂ) ∈ closure DiskRadical.unitBall := by
      rw [DiskRadical.unitBall,closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
      simp
    rw [cardioid_image,show (1/4:ℂ) = cardioidParam 1 by norm_num [cardioidParam]]
    exact mem_closure_image (by unfold cardioidParam;fun_prop) h₀
  intro z hz
  refine ⟨⟨hz.1,?_⟩,?_⟩
  · intro hm
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hz.2 mainCardioid (isOpen_mainCardioid.mem_nhds hm)
    exact Set.disjoint_left.mp hd hy' (subset_closure hy)
  rintro (rfl : z = 1/4)
  rw [wake_formula hw,mem_insert_iff] at hz
  exact Set.disjoint_left.mp hd (hz.resolve_left (Ne.symm hn)).2 he

theorem satellite_limb (hp : 0 < p) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den V θ (D,param x))
    (h : IsConnected S) (ht : MapsTo param S D) (hx : x ∈ closure S) :
    ∃ B, BoundedLimb x B ∧ S ⊆ B ∧ InjOn param (insert x B) := by
  obtain ⟨m,y,ξ,η,f,_,e⟩ := sector_of_step hp hq (angle_order θ) hs
  obtain ⟨b,hb,hb'⟩ := (component_iff (locus_eq _)).mp hs.1
  change D = _ at hb'
  have hm : D ⊆ mandelbrotSet := by
    rw [hb']
    exact (connectedComponentIn_subset _ _).trans ((locus_interior _).trans interior_subset)
  obtain ⟨B,hB,hi,_,hj⟩ := over_wake e.wake (wake_outside e.wake (not_cusp hp hq hs.2))
    h (fun _ hz => ⟨hm (ht hz),e.child (ht hz)⟩) hx
  exact ⟨B,hB,hi,hj⟩

end LeanLibrary.RotationSheets
