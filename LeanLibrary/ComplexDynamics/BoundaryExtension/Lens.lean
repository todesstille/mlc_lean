module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem lens_meets_disk {l m w : ℂ} {r s : ℝ} (hl : l ∈ closedDisk) (hm : m ∈ closedDisk)
    (hw : w ∈ ball l r) (hw' : w ∈ ball m s) :
    ∃ z ∈ ball l (2*r) ∩ ball m (2*s), z ∈ disk := by
  -- BEGIN PROOF
  have hr := nonempty_ball.mp ⟨w, hw⟩
  have hs := nonempty_ball.mp ⟨w, hw'⟩
  have hdist : dist l m < r + s := by
    have h := dist_triangle l w m
    rw [dist_comm l w] at h
    linarith [mem_ball.mp hw, mem_ball.mp hw']
  have hcl : closedDisk = closure disk := (closure_ball (0 : ℂ) one_ne_zero).symm
  have hopen : IsOpen (ball l (2*r) ∩ ball m (2*s)) := isOpen_ball.inter isOpen_ball
  rcases le_total r s with hrs | hsr
  · have hin : l ∈ ball l (2*r) ∩ ball m (2*s) :=
      ⟨mem_ball_self (by linarith), mem_ball.mpr (by linarith)⟩
    exact mem_closure_iff_nhds.mp (hcl ▸ hl) _ (hopen.mem_nhds hin)
  · have hin : m ∈ ball l (2*r) ∩ ball m (2*s) :=
      ⟨mem_ball.mpr (by rw [dist_comm]; linarith), mem_ball_self (by linarith)⟩
    exact mem_closure_iff_nhds.mp (hcl ▸ hm) _ (hopen.mem_nhds hin)
  -- END PROOF

end LeanLibrary.BoundaryExtension
