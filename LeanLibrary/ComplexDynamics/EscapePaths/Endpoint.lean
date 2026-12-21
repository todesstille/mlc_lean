module

public import LeanLibrary.ComplexDynamics.EscapePaths.Convergence

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {γ : ℝ → ℂ} {b : ℝ} {x : ℕ → ℂ} {l : Filter ℝ}

variable [l.NeBot]

theorem Cluster.full (a : Cluster F k γ b l x) (h : Flight F D k γ b p)
    (s : Sheet F D) (d : DisksAt F D 1) (hi : i ≤ k) :
    Tendsto (mark F i ∘ γ) (𝓝[<] b) (𝓝 (x i)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hh⟩ := a.stays h s d hi ε hε
  obtain ⟨q,hq,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.active.and
    (((a.converges h s d).eventually (ball_mem_nhds _ hr)).and
      (h.last.eventually (ball_mem_nhds p hr))))
  have hx : ∀ᶠ t in l, ∀ j ∈ Iic k, dist (mark F j (γ t)) (x j) < r :=
    (eventually_all_finite (finite_Iic k)).mpr fun j hj =>
      Metric.tendsto_nhds.mp (a.conv j hj) r hr
  obtain ⟨t,ht,htx⟩ := (((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT hq)).filter_mono a.fine).and hx).exists
  have hc : ContinuousOn γ (Ioo q b) := fun _ h => (hI h).1.2.continuousWithinAt
  have hu : Tube F D k x r (γ '' Ioo q b) (γ t) := by
    refine ⟨(isConnected_Ioo hq).image _ hc, mem_image_of_mem _ ht,?_,?_,?_,htx⟩
    · rintro _ ⟨z,hz,rfl⟩; exact (hI hz).1.1
    · exact image_subset_iff.mpr fun _ hz => (hI hz).2.1
    · rw [a.last h]
      rintro _ ⟨z,hz,rfl⟩; exact (hI hz).2.2
  filter_upwards [Ioo_mem_nhdsLT hq] with t' ht'
  exact hh _ _ hu (mem_image_of_mem _ ht')

theorem Cluster.inside (a : Cluster F k γ b l x) (h : Flight F D k γ b p)
    (s : Sheet F D) (d : DisksAt F D 1) (hi : i < k) : x i ∈ D := by
  have hn := a.nz h s (Nat.zero_le k)
  have ht := a.converges h s d
  refine (s.disks d (div_ne_zero (a.nz h s hi) hn)).tail a.fine
    (a.conv i hi.le) (h.along s hi) ?_
  apply ((a.full h s d hi).div ht hn).congr'
  filter_upwards [ht.eventually (eventually_ne_nhds hn)] with t hne
  change mark F (i+1) (γ t) / γ t = F (mark F i (γ t))
  rw [advance,mul_div_cancel_left₀ _ hne]

/-- Compactness at the end of any continuous lift of a finite exit.
The limiting target may lie on the boundary. The inverse disks over 1
are the only geometric input beyond the regular covering. -/
theorem Flight.endpoint (h : Flight F D k γ b p) (s : Sheet F D) (d : DisksAt F D 1) :
    ∃ v ∈ Fiber F D p k, Tendsto γ (𝓝[<] b) (𝓝 v) := by
  obtain ⟨x,a⟩ := h.cluster s
  have he (i : ℕ) (hi : i ≤ k) : mark F i (x 0) = x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [advance,ih (by omega),a.next s hi (a.inside h s d hi)]
  exact ⟨x 0,⟨fun i hi => (he i hi.le).symm ▸ a.inside h s d hi,
    (he k le_rfl).trans (a.last h)⟩,a.converges h s d⟩

end LeanLibrary.EscapePaths
