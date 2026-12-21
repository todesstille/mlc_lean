module

public import LeanLibrary.ComplexDynamics.Schleicher.Lines

/-! Lift connected neighborhoods from the frontier to the entire
closed set. No restriction on the geometry of the interior components. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}

/-- In a ball centered on the frontier, an interior point can be joined
to some frontier point by a subcontinuum of the closed ball. -/
theorem frontier_bridge (hm : IsClosed M) (hx : x ∈ frontier M)
    {r : ℝ} (hy : y ∈ ball x r ∩ M) :
    ∃ z ∈ ball x r ∩ frontier M, y ∈ connectedComponentIn (closedBall x r ∩ M) z := by
  have hb : y ∈ closedBall x r ∩ M := ⟨ball_subset_closedBall hy.1,hy.2⟩
  by_cases hi : y ∈ interior M
  case neg => exact ⟨y,⟨hy.1,subset_closure hy.2,hi⟩,mem_connectedComponentIn hb⟩
  let A := ball x r ∩ interior M
  let C := connectedComponentIn A y
  have ht : y ∈ C := mem_connectedComponentIn ⟨hy.1,hi⟩
  have ho : IsOpen C := (isOpen_ball.inter isOpen_interior).connectedComponentIn
  have he : x ∉ C := fun h => hx.2 (connectedComponentIn_subset A y h).2
  have ha : closure C ⊆ closedBall x r ∩ M := closure_minimal
    ((connectedComponentIn_subset A y).trans
      (inter_subset_inter ball_subset_closedBall interior_subset)) (isClosed_closedBall.inter hm)
  have hp : (ball x r ∩ frontier C).Nonempty := by
    by_contra hn
    have hu : ball x r ⊆ C ∪ (closure C)ᶜ := by
      intro z hz
      by_cases hw : z ∈ C
      · exact Or.inl hw
      exact Or.inr fun h => hn ⟨z,hz,h,fun h' => hw (interior_subset h')⟩
    have hr : x ∈ ball x r := mem_ball_self (pos_of_mem_ball hy.1)
    obtain ⟨_,_,h,h'⟩ := isPreconnected_ball C _ ho isClosed_closure.isOpen_compl hu
      ⟨_,hy.1,ht⟩ ⟨_,hr,(hu hr).resolve_left he⟩
    exact h' (subset_closure h)
  obtain ⟨z,hz,hz'⟩ := hp
  have hzi : z ∉ interior M := by
    intro hzM
    have hzA : z ∈ A := ⟨hz,hzM⟩
    have hcl := cut_edge (x := y) (isOpen_ball.inter isOpen_interior :
      IsOpen A).isClosed_compl
    rw [compl_compl] at hcl
    exact hcl hz' hzA
  exact ⟨z,⟨hz,subset_closure (ha hz'.1).2,hzi⟩,
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      hz'.1 ha (subset_closure ht)⟩

/-- Local connectedness of the frontier at a point passes to the
entire closed set, without requiring local connectedness elsewhere. -/
theorem local_of_frontier (hm : IsClosed M) (h : ConnectedAtPoint (frontier M) x) :
    ConnectedAtPoint M x := by
  have hx := hm.frontier_subset h.1
  refine ⟨hx,fun U hu => ?_⟩
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhdsWithin_iff.mp hu
  obtain ⟨V,hV,hv,hc⟩ := h.2 (ball x R) (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let r := min ε (R/2)
  have hp : 0 < r := lt_min hε (by positivity)
  have hlt : r < R := (min_le_right _ _).trans_lt (by linarith)
  have ha : x ∈ ball x R ∩ M := ⟨mem_ball_self hR,hx⟩
  have hb : V ⊆ connectedComponentIn (ball x R ∩ M) x :=
    hc.isPreconnected.subset_connectedComponentIn (mem_of_mem_nhdsWithin h.1 hV)
      (fun _ hz => ⟨(hv hz).2,hm.frontier_subset (hv hz).1⟩)
  refine ⟨connectedComponentIn (ball x R ∩ M) x,Metric.mem_nhdsWithin_iff.mpr ⟨r,hp,?_⟩,
    (connectedComponentIn_subset _ _).trans (subset_inter inter_subset_right hr),
    isConnected_connectedComponentIn_iff.mpr ha⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := frontier_bridge hm h.1 hy
  have hz' := hb (he ⟨ball_subset_ball (min_le_left _ _) hz.1,hz.2⟩)
  rw [connectedComponentIn_eq hz']
  exact connectedComponentIn_mono z (inter_subset_inter_left M (closedBall_subset_ball hlt)) hzy

/-- The pointwise local connectivity implication of Schleicher,
Proposition 3.5, for the full rational separation-line definition. -/
theorem local_at_trivial_fiber (hx : x ∈ mandelbrotSet) (hf : fiber x ⊆ {x}) :
    ConnectedAtPoint mandelbrotSet x := by
  by_cases hi : x ∈ interior mandelbrotSet
  · refine ⟨hx,fun U hu => ?_⟩
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (mem_interior_iff_mem_nhds.mp hi)
        (show U ∈ 𝓝 x by rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hu))
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),hb,
      ⟨⟨_,mem_ball_self hr⟩,isPreconnected_ball⟩⟩
  exact local_of_frontier isClosed_mandelbrotSet (frontier_local ⟨subset_closure hx,hi⟩ hf)

end LeanLibrary.Schleicher
