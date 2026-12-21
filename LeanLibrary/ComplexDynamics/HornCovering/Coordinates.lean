module

public import LeanLibrary.ComplexDynamics.ProperInverseDisk.Result

/-! Analytic inverse branches of both Fatou coordinates away from the critical mark. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornCovering

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

/-- The complements of the marked values upstairs and on the incoming plane. -/
def free := {z : ℂ | turn z ≠ 1}

def target := basin ∩ coord ⁻¹' free

theorem free_open : IsOpen free :=
  isClosed_eq ((show Differentiable ℂ turn from fun x => (turn_jet.1 x (mem_univ _)).differentiableAt).continuous) continuous_const |>.isOpen_compl

theorem target_open : IsOpen target :=
  (continuousOn_open_iff basin_open).mp incoming_analytic.continuousOn _ free_open

def phi := basin.indicator coord

theorem phi_near (hz : z ∈ basin) : phi =ᶠ[𝓝 z] coord :=
  (basin_open.eventually_mem hz).mono fun _ h => indicator_of_mem h _

theorem incoming_domain : phi ⁻¹' free = target := by
  ext w
  by_cases hw : w ∈ basin
  · simp [target,phi,hw]
  · simp [target,phi,hw,free,turn_jet.2.1]

theorem incoming_holo : AnalyticOnNhd ℂ phi basin :=
  fun _ hz => (incoming_analytic _ hz).congr (phi_near hz).symm

theorem incoming_cover : IsCoveringMapOn phi free := by
  apply ProperInverseDisk.covering free_open incoming_holo
  · rw [incoming_domain]; exact inter_subset_left
  · rw [incoming_domain]
    intro z hz
    rw [(phi_near hz.1).deriv_eq]
    exact incoming_free hz.1 hz.2
  · intro x _
    refine ⟨1,one_pos,fun S hS hs hm => ?_⟩
    have hu : closure S ⊆ basin := by
      apply IncomingCompactness.compact hS hs (a := 1+‖x‖)
      intro w hw
      have hh := mem_ball.mp (hm hw)
      rw [(phi_near (hs hw)).self_of_nhds,dist_eq_norm] at hh
      linarith [norm_sub_norm_le (coord w) x]
    have hc : IsCompact (ExteriorLogarithm.filled (1/4)) := by
      apply Polynomial.isCompact_filledJuliaSet
      simp
    exact ⟨hc.of_isClosed_subset isClosed_closure (fun _ hz => stays_filled (hu hz)),hu⟩

theorem outgoing_cover : IsCoveringMapOn trace target := by
  refine ProperInverseDisk.covering target_open LavaursFibers.first_entire
    (subset_univ _) (fun z hz => outgoing_free hz.1 hz.2) ?_
  intro x hx
  obtain ⟨b,hb,hb'⟩ := confinement hx.1
  refine ⟨b,hb,fun S hs _ hm => ?_⟩
  obtain ⟨C,hC⟩ := hb' _ hs (fun _ hw => hm hw)
  exact ⟨(isCompact_closedBall (0:ℂ) C).of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hz => mem_closedBall_zero_iff.mpr (hC _ hz)) isClosed_closedBall),
    subset_univ _⟩

end LeanLibrary.HornCovering
