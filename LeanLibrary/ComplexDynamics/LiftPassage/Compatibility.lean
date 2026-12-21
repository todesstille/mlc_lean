module

public import LeanLibrary.ComplexDynamics.LiftPassage.Uniform

/-! Projection, cancellation and compatibility of all forward pieces. -/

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

variable {i j : ℕ}

theorem Passage.distinct (p : Passage h a D R ρ W) : fixedPt h a ≠ 0 := by
  intro he
  have hn := p.control.input.lower
  rw [he,norm_zero,mul_zero] at hn
  exact (norm_pos_iff.mpr p.control.input.nonzero).not_ge hn

theorem Passage.cancel (p : Passage h a D R ρ W)
    (hz : z ∈ theta a D) (hw : w ∈ theta a D)
    (he : tau a (fixedPt h a) (liftMap h a z) = tau a (fixedPt h a) (liftMap h a w)) :
    tau a (fixedPt h a) z = tau a (fixedPt h a) w := by
  have hd := p.control.input.nonzero
  obtain ⟨k,hk⟩ := (deck hd p.distinct (p.lift.outputs hz) (p.lift.outputs hw)).mp he
  have hs := (theta_translate k).mpr hw
  have ht := (deck hd p.distinct (p.lift.inputs hs) (p.lift.inputs hw)).mpr ⟨k,rfl⟩
  have hm : liftMap h a z = liftMap h a (w+k/a) := by
    rw [hk,liftMap,liftMap,ht]
    ring
  exact (deck hd p.distinct (p.lift.inputs hz) (p.lift.inputs hw)).mpr
    ⟨k,p.lift.injective hz hs hm⟩

theorem Passage.inside (p : Passage h a D R ρ W) (hz : z ∈ strip)
    (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) : path h a W z n ∈ theta a D :=
  (p.chain hz hn).2.2.1

theorem Passage.unique (p : Passage h a D R ρ W) (hz : z ∈ slice) (hw : w ∈ slice)
    (hi : (i:ℝ)+reserve R D ≤ a⁻¹.re) (hj : (j:ℝ)+reserve R D ≤ a⁻¹.re)
    (he : tau a (fixedPt h a) (path h a W z i) = tau a (fixedPt h a) (path h a W w j)) :
    z+i = w+j := by
  have hs := slice_strip hz
  have ht := slice_strip hw
  have hl : loss ≤ reserve R D := le_max_left _ _
  induction i generalizing j with
  | zero =>
    have hu := single_return p.control (p.chain ht hj).1 (by linarith) hw hz
      (p.lift.inputs (p.inside ht hj)) (p.lift.inputs (p.inside hs hi)) p.distinct he.symm
    rw [Nat.cast_zero,add_zero,hu]
  | succ i ih =>
    cases j with
    | zero =>
      have hu := single_return p.control (p.chain hs hi).1 (by linarith) hz hw
        (p.lift.inputs (p.inside hs hi)) (p.lift.inputs (p.inside ht hj)) p.distinct he
      rw [Nat.cast_zero,add_zero,hu]
    | succ j =>
      push_cast at hi hj ⊢
      have hi' : (i:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
      have hj' : (j:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
      rw [path_step,path_step] at he
      have hu := ih hi' hj' (p.cancel (p.inside hs hi') (p.inside ht hj') he)
      rw [← add_assoc,← add_assoc,hu]

theorem adjacent {F : ℂ → ℂ} (hf : Fundamental F W R ρ) (hz : z ∈ slice) (hw : w ∈ slice)
    (he : z+n = w) : F^[n] (W z) = W w := by
  have hr := congrArg Complex.re he
  rw [add_re,natCast_re] at hr
  have hn : n < 2 := by
    have hu : (n:ℝ) < 2 := by linarith [hz.1,hw.2]
    exact_mod_cast hu
  interval_cases n
  · simpa using congrArg W he
  · rw [Nat.cast_one] at he
    have hs : z ∈ seam := seam_iff.mpr ⟨by linarith [hz.1],by norm_num at hr; linarith [hw.2]⟩
    rw [← he, hf.conjugates _ hs,iterate_one]

theorem compatible_le (hf : Fundamental (liftMap h a) W R ρ) (hz : z ∈ slice)
    (hw : w ∈ slice) (he : z+i = w+j) (hj : j ≤ i) :
    path h a W z i = path h a W w j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.cast_add,add_comm (j:ℂ),← add_assoc] at he
  have hu := adjacent hf hz hw (add_right_cancel he)
  rw [path,path,iterate_add_apply,hu]

theorem compatible (hf : Fundamental (liftMap h a) W R ρ) (hz : z ∈ slice)
    (hw : w ∈ slice) (he : z+i = w+j) :
    path h a W z i = path h a W w j := by
  rcases le_total j i with hs|hs
  · exact compatible_le hf hz hw he hs
  exact (compatible_le hf hw hz he.symm hs).symm

theorem Passage.analytic (p : Passage h a D R ρ W) (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) :
    AnalyticOnNhd ℂ (fun z => path h a W z n) strip := by
  intro z hz
  induction n with
  | zero => exact p.control.start.chart.analytic _ hz
  | succ n ih =>
    push_cast at hn
    have hu : (n:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
    simp only [path_step]
    exact (p.lift.analytic _ (p.inside hz hu)).comp (f := fun z => path h a W z n) (ih hu)

end LeanLibrary.LiftPassage
