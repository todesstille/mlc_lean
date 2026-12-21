module

public import LeanLibrary.ComplexDynamics.LiftPassage.Variation

/-! Uniform holomorphic continuation up to a constant loss in strip width. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {D₀ r R₀ : ℝ} {N : ℕ}

/-- The two strips have the same height coordinate. In the plane the two
ends of the strip land at the marked fixed points. -/
structure Long (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (N : ℕ) (X Y : ℂ → ℂ) : Prop where
  lifted : AnalyticOnNhd ℂ X (wide N)
  range : MapsTo X (wide N) (theta a D)
  shift : ∀ z ∈ wide N, z+1 ∈ wide N → X (z+1) = liftMap h a (X z)
  projection : Y = tau a (fixedPt h a) ∘ X
  analytic : AnalyticOnNhd ℂ Y (wide N)
  univalent : InjOn Y (wide N)
  avoids : MapsTo Y (wide N) (punctures (fixedPt h a))
  abel : ∀ z ∈ wide N, ∀ w ∈ wide N, twist h (turn a) (Y z) = Y w ↔ z+1 = w
  ends : ∀ {l : Filter ℂ}, (∀ᶠ z in l, z ∈ wide N) →
    (Tendsto im l atTop → Tendsto Y l (𝓝 0)) ∧
    (Tendsto im l atBot → Tendsto Y l (𝓝 (fixedPt h a)))

theorem Passage.long (p : Passage h a D R ρ W) (hn : (N:ℝ)+1+reserve R D ≤ a⁻¹.re)
    (ha : 0 < a.re) : Long h a D N (extended h a W N) (projected h a W N) := by
  have ht : (N:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
  have hf := p.wide_analytic ht
  have hr : MapsTo (extended h a W N) (wide N) (regularSet a) :=
    fun _ hz => p.lift.inputs (p.wide_inside ht hz)
  refine ⟨hf,p.wide_inside ht,fun _ hz hw => p.wide_lift hz hw,rfl,?_,p.wide_unique ht,
    fun _ hz => tau_maps p.distinct (hr hz),fun _ hz _ hw => p.wide_equation hn hz hw,?_⟩
  · intro z hz
    exact (tau_analytic a _ _ (hr hz)).comp (f := extended h a W N) (hf z hz)
  · intro l hy
    exact p.ends (y := id) ht ha hy

def length (a : ℂ) (R D : ℝ) : ℕ := ⌊a⁻¹.re - (reserve R D+1)⌋₊

theorem length_width (a : ℂ) (R D : ℝ) :
    a⁻¹.re - (reserve R D+1) < (length a R D : ℝ)+1 := Nat.lt_floor_add_one _

theorem length_fits (ha : reserve R D+1 ≤ a⁻¹.re) :
    (length a R D : ℝ)+1+reserve R D ≤ a⁻¹.re := by
  have ht : (length a R D : ℝ) ≤ a⁻¹.re - (reserve R D+1) := Nat.floor_le (sub_nonneg.mpr ha)
  linarith

theorem Parameters.uniform (q : Parameters D₀ r R₀ ε ρ D R) (M : ℝ) :
    ∃ δ > 0, δ ≤ r ∧ ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
      M ≤ a⁻¹.re - (reserve R D+1) ∧ Passage h a D R ρ (initial h a R) ∧
      ∀ N : ℕ, (N:ℝ)+1+reserve R D ≤ a⁻¹.re →
        Long h a D N (extended h a (initial h a R) N) (projected h a (initial h a R) N) ∧
        MapsTo (projected h a (initial h a R) N) (wide N) localDisk := by
  obtain ⟨δ,hd,hr,ht⟩ := q.radius (M + (reserve R D+1))
  refine ⟨δ,hd,hr,?_⟩
  intro f hf b hb hne hs
  obtain ⟨he,hu,hl⟩ := ht b hb hne hs
  have hp : 0 < b.re := by
    by_contra! hle
    exact hne (Complex.ext (by rw [zero_re]; linarith [abs_nonneg b.im])
      (by simp only [zero_im]; exact abs_nonpos_iff.mp (hs.trans hle)))
  have hb' := ball_subset_ball hr hb
  have p := q.start hf hb' he hu
  have hv := (q.setup.provides f hf b hb' hne).valid
  refine ⟨by linarith,p,fun N hn => ⟨p.long hn hp,?_⟩⟩
  intro z hz
  exact (hv (theta_mono q.exclusion ((p.wide_inside (by linarith)) hz))).2

/-- The order of quantifiers makes the additive loss independent of the map,
angle and requested minimum length. This is the unnormalized long strip. -/
theorem long_strip :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ M : ℝ, ∃ δ > 0, ∀ h ∈ baseClass,
      ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
        M < (length a R D : ℝ)+1 ∧ a⁻¹.re - (reserve R D+1) < (length a R D : ℝ)+1 ∧
        Long h a D (length a R D) (extended h a (initial h a R) (length a R D))
          (projected h a (initial h a R) (length a R D)) ∧
        MapsTo (projected h a (initial h a R) (length a R D)) (wide (length a R D)) localDisk := by
  obtain ⟨D₀,r,R₀,ε,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  refine ⟨D,R,by linarith [q.large,precision_large],by linarith [q.large,q.distance,precision_large],?_⟩
  intro M
  obtain ⟨δ,hd,_,hu⟩ := q.uniform (max M 0)
  refine ⟨δ,hd,?_⟩
  intro f hf b hb hn hs
  obtain ⟨he,_,hl⟩ := hu f hf b hb hn hs
  have ht := length_width b R D
  exact ⟨((le_max_left _ _).trans he).trans_lt ht,ht,
    hl _ (length_fits (by linarith [le_max_right M 0]))⟩

end LeanLibrary.LiftPassage
