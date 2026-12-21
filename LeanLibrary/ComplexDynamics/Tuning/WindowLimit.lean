module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnRoots

/-! Periodic approximation in an arbitrary infinite return itinerary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding
open LeanLibrary.FiniteExceptions LeanLibrary.ExternalEscape

variable {d w u v : ℂ} {m n i j N : ℕ} {α β : ℝ} {K : Set ℂ}

/-- No periodicity or landing property is imposed. -/
def angularCantor (α β : ℝ) (m : ℕ) :=
  {u | ∀ j : ℕ, squareIter ((m+1)*j) u ∈ closedWindows α β m}

theorem orbit_in_arc (h : WakeData α β m w) (hu : u ∈ angularCantor α β m) (j : ℕ) :
    ∃ t ∈ Icc α β, (squareIter (m+1))^[j] u = direction t := by
  rw [iter_squareIter]
  rcases hu j with ⟨_,⟨t,ht,rfl⟩,he⟩ | ⟨_,⟨t,ht,rfl⟩,he⟩
  · exact ⟨_,pull_maps h false ht,he.symm⟩
  · exact ⟨_,pull_maps h true ht,he.symm⟩

theorem orbit_trace (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (N : ℕ) :
    ∃ t ∈ Icc α β, u = direction (pullWord α β m (digits α β m N u) t) := by
  obtain ⟨t,ht,he⟩ := orbit_in_arc h hu N
  refine ⟨t,ht,(word_trace h _ ht).mpr ⟨he,?_⟩⟩
  intro i
  have hh := hu i
  rw [← iter_squareIter] at hh
  unfold digits
  rcases hh with hh|hh <;> rw [read_digit h hh] <;> assumption

theorem same_cylinder (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (hv : v ∈ angularCantor α β m) {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β)
    (he : u = direction s) (hf : v = direction t)
    (hw : digits α β m N u = digits α β m N v) :
    dist s t ≤ (β-α) / ((2:ℝ)^(m+1))^N := by
  obtain ⟨a,ha,ha'⟩ := orbit_trace h hu N
  obtain ⟨b,hb,hb'⟩ := orbit_trace h hv N
  have hi := gap_injective (root_portrait h).2.choose_spec.upper
  have h1 := hi hs (word_maps h _ ha) (he.symm.trans ha')
  have h2 := hi ht (word_maps h _ hb) (hf.symm.trans hb')
  rw [Real.dist_eq,h1,h2,hw,word_difference,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < ((2:ℝ)^(m+1))^N)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [ha.1,hb.2],
    by linarith [ha.2,hb.1]⟩) (by positivity)

theorem angular_approximation (h : WakeData α β m w) {s : ℝ} (hs : s ∈ Icc α β)
    (hu : direction s ∈ angularCantor α β m) (hn : 0 < N) :
    ∃ t ∈ Icc α β, ∃ d ∈ returnLocus α β m w ∩ exceptionSet ((m+1)*N),
      ParameterLands (direction t) d ∧ direction t ∈ returnAngles α β m N ∧
      digits α β m N (direction s) = digits α β m N (direction t) ∧
      dist s t ≤ (β-α) / ((2:ℝ)^(m+1))^N := by
  obtain ⟨v,⟨hv,he⟩,_⟩ := word_realized h hn (digits α β m N (direction s))
  obtain ⟨t,ht,ht'⟩ := orbit_in_arc h hv.2 0
  change v = direction t at ht'
  subst v
  have hq := Nat.mul_pos (Nat.succ_pos m) hn
  obtain ⟨d,hd,_⟩ := periodic_parameter_landing hq hv.1
  obtain ⟨_,_,n,hk,K,hK,_⟩ := landing_parabolic hq hv.1 hd
  refine ⟨t,ht,d,⟨(return_angle_iff h hn hv.1 hd).mp hv,⟨n,K,hk,hK⟩⟩,hd,hv,he.symm,?_⟩
  exact same_cylinder h hu hv.2 hs ht rfl rfl he.symm

theorem window_compact (α β : ℝ) (m : ℕ) : IsCompact (closedWindows α β m) := by
  have hd : Continuous direction := by unfold LeanLibrary.DynamicalRays.direction; fun_prop
  rw [closedWindows,left_digit,right_digit]
  exact (isCompact_Icc.image hd).union (isCompact_Icc.image hd)

theorem cantor_compact (α β : ℝ) (m : ℕ) : IsCompact (angularCantor α β m) := by
  have hc : IsClosed (angularCantor α β m) := by
    have he : angularCantor α β m =
        ⋂ j : ℕ, (squareIter ((m+1)*j)) ⁻¹' closedWindows α β m := by
      ext; simp [angularCantor]
    rw [he]
    exact isClosed_iInter fun _ => (window_compact _ _ _).isClosed.preimage
      (by unfold squareIter; fun_prop)
  refine (window_compact α β m).of_isClosed_subset hc ?_
  exact fun _ hx => by simpa [squareIter] using hx 0

end LeanLibrary.Tuning
