module

public import LeanLibrary.ComplexDynamics.Tuning.AngularFibers

/-! An explicit tolerance for recovering the integer in a partial return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

variable {w u v z : ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem window_representation (h : WakeData α β m w) {s : ℝ} (hs : s ∈ Icc α β)
    (hu : direction s ∈ closedWindows α β m) :
    ∃ b t, t ∈ Icc α β ∧ s = pullAngle α β m b t := by
  have hi := gap_injective (root_portrait h).2.choose_spec.upper
  rcases hu with ⟨_,⟨t,ht,rfl⟩,he⟩|⟨_,⟨t,ht,rfl⟩,he⟩
  · exact ⟨false,t,ht,hi hs (pull_maps h false ht) he.symm⟩
  · exact ⟨true,t,ht,hi hs (pull_maps h true ht) he.symm⟩

theorem pull_offset (b : Bool) (t : ℝ) :
    2^(m+1)*(pullAngle α β m b t - pullAngle α β m b α) = t-α := by
  simp only [pullAngle,add_sub_add_left_eq_sub,← sub_div,sub_sub_sub_cancel_right]
  exact mul_div_cancel₀ _ (by positivity)

theorem offset_separation (h : WakeData α β m w) (hk : k < m+1)
    (a b : Bool) {l : ℤ} (hl : l ≠ 0) :
    1 ≤ |(2:ℝ)^(m+1)*(pullAngle α β m a α - pullAngle α β m b α) -
      2^(m+1-k)*(l:ℝ)| := by
  let s := pullAngle α β m a α
  let t := pullAngle α β m b α
  have he : direction (angleAfter (m+1) s) = direction (angleAfter (m+1) t) := by
    rw [angle_power,angle_power]
    exact (pull_direction h _ _).trans (pull_direction h _ _).symm
  obtain ⟨q,hq⟩ := equal_phase_period he
  unfold angleAfter at hq
  have hp : (2:ℝ)^(m+1) * (s-t) = q := by linarith
  have hn : q - 2^(m+1-k)*l ≠ 0 := by
    intro hn
    have hc : (2:ℝ)^(m+1)*(s-t) = 2^(m+1-k)*(l:ℝ) := by
      rw [hp]
      exact_mod_cast sub_eq_zero.mp hn
    have hh : (2:ℝ)^k * (s-t) = l := by
      apply mul_left_cancel₀ (by positivity : (2:ℝ)^(m+1-k) ≠ 0)
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk.le,hc]
    have hα := left_mem_Icc.mpr (root_portrait h).2.choose_spec.lower.le
    have hi (d : Bool) : direction (pullAngle α β m d α) ∈ closedWindows α β m := by
      cases d
      · exact Or.inl ⟨_,⟨_,hα,rfl⟩,rfl⟩
      · exact Or.inr ⟨_,⟨_,hα,rfl⟩,rfl⟩
    have hv : squareIter k (direction s) = squareIter k (direction t) := by
      rw [← angle_power,← angle_power,angleAfter,angleAfter,
        show 2^k*s = 2^k*t+(l:ℝ) by linarith,direction_periodic]
    have hj : s = t := gap_injective (root_portrait h).2.choose_spec.upper
      (pull_maps h a hα) (pull_maps h b hα) (window_injective h hk (hi a) (hi b) hv)
    rw [hj,sub_self,mul_zero] at hh
    exact hl (by exact_mod_cast hh.symm)
  change 1 ≤ |(2:ℝ)^(m+1)*(s-t) - 2^(m+1-k)*(l:ℝ)|
  rw [hp]
  have hq' : (1:ℤ) ≤ |q - 2^(m+1-k)*l| := by
    rcases lt_or_gt_of_ne hn with h1|h1
    · rw [abs_of_neg h1]; omega
    · rw [abs_of_pos h1]; omega
  exact_mod_cast hq'

/-- In turns on the chosen lift. Even the two closed windows at a
single level suffice. No later itinerary is required. -/
theorem partial_return_gap (h : WakeData α β m w) (hk : k < m+1)
    {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β)
    (hu : direction s ∈ closedWindows α β m) (hv : direction t ∈ closedWindows α β m)
    {l : ℤ} (hl : l ≠ 0) :
    (1-(β-α))/2^(m+1-k) ≤ |2^k*(s-t)-(l:ℝ)| := by
  obtain ⟨a,x,hx,rfl⟩ := window_representation h hs hu
  obtain ⟨b,y,hy,rfl⟩ := window_representation h ht hv
  have he : (2:ℝ)^(m+1-k)*(2^k*(pullAngle α β m a x-pullAngle α β m b y)-(l:ℝ)) =
      (2:ℝ)^(m+1)*(pullAngle α β m a α-pullAngle α β m b α)-2^(m+1-k)*(l:ℝ)+(x-y) := by
    rw [mul_sub,← mul_assoc,← pow_add,Nat.sub_add_cancel hk.le]
    linarith [pull_offset (m:=m) (α:=α) (β:=β) a x,pull_offset (m:=m) (α:=α) (β:=β) b y]
  rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^(m+1-k)),
    ← abs_of_pos (by positivity : (0:ℝ) < 2^(m+1-k)),← abs_mul,he]
  have hh : |x-y| ≤ β-α := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  exact (sub_le_sub (offset_separation h hk a b hl) hh).trans (abs_sub_abs_le_abs_add _ _)

/-- A common approximate residue and a short enough error bound determine
the integer label, even for two different candidate angles. -/
theorem integer_label_unique (h : WakeData α β m w) (hk : k < m+1)
    {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β)
    (hu : direction s ∈ closedWindows α β m) (hv : direction t ∈ closedWindows α β m)
    {l r : ℤ} {a ε : ℝ}
    (he : 2*ε < (1-(β-α))/2^(m+1-k))
    (hl : |2^k*s-a-(l:ℝ)| ≤ ε) (hr : |2^k*t-a-(r:ℝ)| ≤ ε) :
    l = r ∧ |s-t| ≤ 2*ε/2^k := by
  have hh : |2^k*(s-t)-((l-r:ℤ):ℝ)| ≤ 2*ε := by
    rw [Int.cast_sub]
    rcases abs_le.mp hl with ⟨hl,hl'⟩
    rcases abs_le.mp hr with ⟨hr,hr'⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hv' : l = r := by
    by_contra hn
    exact (not_le_of_gt he) ((partial_return_gap h hk hs ht hu hv (sub_ne_zero.mpr hn)).trans hh)
  rw [hv',sub_self,Int.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)] at hh
  exact ⟨hv', (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])⟩

end LeanLibrary.Tuning
