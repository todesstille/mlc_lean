module

public import LeanLibrary.ComplexDynamics.CriticalInverse.Domain

/-! A common inverse on the slit disk for every member of the base class. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalInverse

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {S : Set ℂ} {φ G : ℂ → ℂ}

/-- Specify the actual domain as well as the map. -/
def Based (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  (f = Qzero ∧ S = univ) ∨ ∃ φ, Represents f φ ∧ S = φ '' domainV

theorem Based.base (h : Based f S) : f ∈ baseClass := by
  rcases h with ⟨rfl,_⟩|⟨φ,hφ,_⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨φ,hφ.normal,hφ.equation⟩

theorem Based.contains (h : Based f S) : ball (0:ℂ) (1/2) ⊆ S := by
  rcases h with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · exact subset_univ _
  intro w hw
  obtain ⟨z,hz,rfl⟩ := cover_half hφ.normal hw
  exact ⟨_,diskParam_geometry.2.2 hz,rfl⟩

theorem Based.analytic (h : Based f S) : AnalyticOnNhd ℂ f S := by
  rcases h with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · intro z _
    unfold Qzero
    exact analyticAt_id.add (analyticAt_const.mul (analyticAt_id.pow 2))
  · exact fun _ hz => (only_critical hφ hz).1

structure Principal (f : ℂ → ℂ) (S : Set ℂ) (G : ℂ → ℂ) : Prop where
  based : Based f S
  analytic : AnalyticOnNhd ℂ G window
  maps : MapsTo G window S
  right : ∀ y ∈ window, f (G y) = y
  origin : G 0 = 0
  boundary : ContinuousWithinAt G window criticalValue
  point : G criticalValue ∈ S
  value : f (G criticalValue) = criticalValue
  critical : deriv f (G criticalValue) = 0
  simple : deriv (deriv f) (G criticalValue) ≠ 0

@[simp] theorem cubic_value : cubic criticalValue = sourcePoint := by simp [cubic]

theorem cubic_boundary : ContinuousWithinAt cubic window criticalValue := by
  refine Metric.continuousWithinAt_iff.mpr fun δ hd => ⟨δ^2,by positivity,?_⟩
  intro y hy ht
  rw [dist_eq_norm,cubic_value]
  rw [dist_eq_norm] at ht
  exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp ((cubic_end hy.1).trans_lt ht)

theorem principal_cubic (h : Represents f φ) :
    Principal f (φ '' domainV) (φ ∘ cubic) := by
  obtain ⟨hc,he,hz,hn⟩ := simple_critical h
  have ha := (normal_regular h.normal domain_open source_mem).1
  refine ⟨Or.inr ⟨φ,h,rfl⟩,fun _ hy =>
    (normal_regular h.normal domain_open (cubic_mem hy)).1.comp (cubic_analytic _ hy.1),
    fun _ hy => mem_image_of_mem φ (cubic_mem hy),fun _ hy =>
      (h.equation (cubic_mem hy)).trans (cubic_right hy.1),
    by rw [comp_apply,cubic_zero,h.normal.map_zero],?_,?_,?_,?_,?_⟩
  · exact (show ContinuousAt φ (cubic criticalValue) by rw [cubic_value]; exact ha.continuousAt
      ).comp_continuousWithinAt cubic_boundary
  all_goals rw [comp_apply,cubic_value]
  · exact hc
  · exact he
  · exact hz
  · exact hn

end LeanLibrary.CriticalInverse
