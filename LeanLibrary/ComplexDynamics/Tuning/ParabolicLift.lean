module

public import LeanLibrary.ComplexDynamics.Tuning.FullTree

/-! Formal parabolic periods, finite root fibers and all component lifts through a boundary point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

open LeanLibrary.RationalAttachments LeanLibrary.FiniteExceptions LeanLibrary.RayExceptions

def fiber (α β : ℝ) (m : ℕ) (w d : ℂ) : Set ℂ :=
  {c | StraightensTo α β m w c d}

def overSet (α β : ℝ) (m : ℕ) (w : ℂ) (D : Set ℂ) : Set ℂ :=
  {c | ∃ d ∈ D, StraightensTo α β m w c d}

theorem cusp_formal : Parabolic 1 (1/4) := by
  obtain ⟨z,hz,hv⟩ := cusp_label
  exact ⟨1,1,z,one_pos,one_pos,rfl,hz,by rw [hv]; exact IsPrimitiveRoot.one⟩

/-- The order of the neutral multiplier stays unchanged. Its exact
period, and hence the formal period, gain the entire return factor. -/
theorem Seed.parabolic_lift (h : Seed α β m w J) (hd : Parabolic n d)
    (he : StraightensTo α β m w c d) :
    ∃ K, IsRoot ((m+1)*n) K c ∧ closure K ⊆ returnLocus α β m w := by
  by_cases hc : c = w
  · subst c
    rw [he.cusp.mpr rfl] at hd
    rw [(least_return hd).unique (least_return cusp_formal),mul_one]
    exact ⟨J,h.root,h.capture⟩
  obtain ⟨a,k,z,ha,hk,hp,hz,hu⟩ := hd
  have ht : value a (d,z) ∈ closedDisk := by simp [closedDisk,hu.norm'_eq_one hk.ne']
  have hl := he.lift_label hc ha ht ⟨z,hz,rfl⟩
  have hg : Parabolic ((m+1)*n) c := by
    obtain ⟨u,hq,hv⟩ := hl
    exact ⟨_,k,u,Nat.mul_pos (Nat.succ_pos m) ha,hk,by rw [hp,Nat.mul_assoc],hq,hv.symm ▸ hu⟩
  obtain ⟨K,hK,_⟩ := unique_root_component hg
  exact ⟨K,hK,capture_by_label h.wake h.front (he.source h.wake) hc hK.1 hK.2.1.1
    (Nat.mul_pos (Nat.succ_pos _) ha) ht hl⟩

theorem Seed.parabolic_finite (h : Seed α β m w J) (hd : Parabolic n d) :
    (fiber α β m w d).Finite := by
  apply (finite_exceptions (Nat.mul_pos (Nat.succ_pos m) (parabolic_positive hd))).subset
  intro c hc
  obtain ⟨K,hK,_⟩ := h.parabolic_lift hd hc
  exact ⟨_,_,dvd_refl _,hK⟩

/-- A point over any closed component belongs to a captured component
of the full product period. At a satellite root it is important to use
the formal period, even though its actual orbit is shorter. -/
theorem Seed.lift_through (h : Seed α β m w J) (hD : IsComponent n D) (hd : d ∈ closure D)
    (he : StraightensTo α β m w c d) :
    ∃ K, IsComponent ((m+1)*n) K ∧ c ∈ closure K ∧ closure K ⊆ returnLocus α β m w := by
  obtain ⟨g,hg⟩ := uniformization_closed hD
  obtain ⟨t,ht,rfl⟩ := (chart_image hg).2.1.symm.subset hd
  by_cases hu : t = 1
  · subst t
    obtain ⟨r,hr,_⟩ := unique_root hD
    rw [root_chart_value hr hg] at he
    obtain ⟨K,hK,hi⟩ := h.parabolic_lift hr.2.2 he
    exact ⟨K,hK.1,hK.2.1.1,hi⟩
  have hl := (hg.multiplier _ ht hu _ hd).mpr rfl
  have hc : c ≠ w := by
    intro hx
    rw [he.cusp.mpr hx] at hl
    exact hu (unique_label (positive hD) one_pos ht (by simp [closedDisk]) hl cusp_label).2
  exact he.capture h.wake h.front hc (positive hD) ht hl

theorem Seed.component_section (h : Seed α β m w J)
    (hK : IsComponent ((m+1)*n) K) (hi : closure K ⊆ returnLocus α β m w)
    (hD : IsComponent n D) (hc : c ∈ closure K) (hd : d ∈ closure D)
    (he : StraightensTo α β m w c d) :
    ∃ T : closure D ≃ₜ closure K,
      ∀ z, StraightensTo α β m w (T z) z := by
  obtain ⟨F,hF⟩ := uniformization_closed hK
  obtain ⟨g,hg⟩ := uniformization_closed hD
  obtain ⟨u,hu⟩ := hF.homeo
  obtain ⟨v,hv⟩ := hg.homeo
  refine ⟨v.symm.trans u,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := v.surjective z
  change StraightensTo α β m w (u (v.symm (v t))) (v t)
  rw [v.symm_apply_apply,hu,hv]
  exact h.match_component (positive hD) hK hi hD hc hd he hF hg t.property

theorem Seed.section_unique (h : Seed α β m w J)
    {T : closure D ≃ₜ closure K}
    (ht : ∀ z, StraightensTo α β m w (T z) z)
    (hc : c ∈ closure K) (d : closure D) (he : StraightensTo α β m w c d) :
    (T d : ℂ) = c := by
  obtain ⟨z,hz⟩ := T.surjective ⟨c,hc⟩
  have hh := ht z
  rw [hz] at hh
  have heq : z = d := Subtype.ext (hh.unique h.wake he)
  exact heq ▸ congrArg Subtype.val hz

end LeanLibrary.Tuning
