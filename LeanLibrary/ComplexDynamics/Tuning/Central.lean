module

public import LeanLibrary.ComplexDynamics.Tuning.Parameter

/-! The central component and all of its boundary values as an actual restriction of straightening. -/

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

open LeanLibrary.CanonicalRays LeanLibrary.CardioidPortrait LeanLibrary.ClosedComponents

/-- The restriction to the closed central component is a homeomorphism.
The graph condition tests against *all* complex parameters. -/
theorem central_tuning_of_capture (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hj : closure J ⊆ returnLocus α β m w) :
    ∃ T : closure mainCardioid ≃ₜ closure J, ∀ c : closure J, ∀ d : ℂ,
      StraightensTo α β m w c d ↔ (T.symm c : ℂ) = d := by
  obtain ⟨F,hF,h1⟩ := rooted_chart hr
  obtain ⟨e,he⟩ := hF.homeo
  obtain ⟨q,hq⟩ := cardioid_chart
  refine ⟨q.symm.trans e,?_⟩
  intro c d
  obtain ⟨t,rfl⟩ := e.surjective c
  change StraightensTo α β m w (e t) d ↔ (q (e.symm (e t)) : ℂ) = d
  rw [e.symm_apply_apply,hq,he,parameter_formula hw hr hj hF h1 t.property,eq_comm]

theorem central_tuning (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : CharacteristicGap w (seriesAt w) x α β m) :
    ∃ T : closure mainCardioid ≃ₜ closure J, ∀ c : closure J, ∀ d : ℂ,
      StraightensTo α β m w c d ↔ (T.symm c : ℂ) = d :=
  central_tuning_of_capture hw hr (component_capture hr hw hg)

theorem central_tuning_unique {T T' : closure mainCardioid ≃ₜ closure J}
    (h : ∀ c : closure J, ∀ d : ℂ, StraightensTo α β m w c d ↔ (T.symm c : ℂ) = d)
    (h' : ∀ c : closure J, ∀ d : ℂ, StraightensTo α β m w c d ↔ (T'.symm c : ℂ) = d) :
    T = T' := by
  have he : T.symm = T'.symm :=
    Homeomorph.ext fun c => Subtype.ext ((h c _).mp ((h' c _).mpr rfl))
  exact congrArg Homeomorph.symm he

open LeanLibrary.RationalAttachments LeanLibrary.TowerCriticalVisits

theorem satellite_parameter {θ : ℚ} (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hj : closure J ⊆ returnLocus α β m w) (hq : 1 < θ.den)
    (hs : IsSatelliteRoot (m+1) J K θ c) :
    StraightensTo α β m w c (cardioidParam (rotation θ)) := by
  obtain ⟨F,hF,h1⟩ := rooted_chart hr
  have hu := (angle_order θ).norm'_eq_one (by omega)
  have ht : rotation θ ∈ closedDisk := by simp [closedDisk,hu]
  have hn := (angle_order θ).ne_one hq
  obtain ⟨hc,z,hz,hv⟩ := hs
  have he := (hF.multiplier _ ht hn c hc.1).mp ⟨z,hz.2.2,hv⟩
  exact he ▸ (parameter_formula hw hr hj hF h1 ht).mpr rfl

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

/-- For each satellite level, the canonical inverse on the closed cardioid
takes the cusp to the old root and the next rational multiplier to the
next root. No growth or bounded type assumption on the sequence is needed. -/
theorem satellite_tuning (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ∃! T : closure mainCardioid ≃ₜ closure (B (i+1)),
      (∀ c : closure (B (i+1)), ∀ d : ℂ,
        StraightensTo (S i).a (S i).b (S i).m (roots i) c d ↔ (T.symm c : ℂ) = d) ∧
      (∀ d : closure mainCardioid, (T d : ℂ) = roots i ↔ (d : ℂ) = 1/4) ∧
      (∀ d : closure mainCardioid, (T d : ℂ) = roots (i+1) ↔
        (d : ℂ) = cardioidParam (rotation (θ (i+1)))) := by
  have hw := (S i).data.wake
  have hr := (S i).data.root
  have hj := level_capture S i
  obtain ⟨T,ht⟩ := central_tuning_of_capture hw hr hj
  have he (c : closure (B (i+1))) (u : ℂ)
      (hs : StraightensTo (S i).a (S i).b (S i).m (roots i) c u) (d : closure mainCardioid) :
      (T d : ℂ) = c ↔ (d : ℂ) = u := by
    rw [← (ht c u).mp hs]
    exact ⟨fun h => congrArg Subtype.val ((T.symm_apply_apply d).symm.trans
      (congrArg T.symm (Subtype.ext h))),fun h => congrArg Subtype.val
      ((congrArg T (Subtype.ext h)).trans (T.apply_symm_apply c))⟩
  have hs : IsSatelliteRoot ((S i).m+1) (B (i+1)) (B (i+1+1)) (θ (i+1)) (roots (i+1)) :=
    (S i).length ▸ (h.attaches (i+1)).2
  exact ⟨T,⟨ht,he ⟨_,hr.2.1.1⟩ _ (Or.inl ⟨rfl,rfl⟩),
    he ⟨_,hs.1.1⟩ _ (satellite_parameter hw hr hj (h.large _) hs)⟩,
    fun _ h' => central_tuning_unique h'.1 ht⟩

end LeanLibrary.Tuning
