module

public import LeanLibrary.ComplexDynamics.Tuning.TowerTrace

/-! Two points in the angular set can first coincide only after a complete return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

variable {w u v z : ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem square_comp (i j : ℕ) (u : ℂ) :
    squareIter (i+j) u = squareIter j (squareIter i u) := by
  simp only [squareIter,pow_add,pow_mul]

theorem square_later (hu : squareIter i u = squareIter i v) (hi : i ≤ j) :
    squareIter j u = squareIter j v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [square_comp,square_comp,hu]

/-- At the penultimate step the two inverse images over any angle are
distinct. The offset is independent of the chosen angle. -/
theorem penultimate_separation (h : WakeData α β m w) (t : ℝ) :
    squareIter m (direction (pullAngle α β m false t)) ≠
    squareIter m (direction (pullAngle α β m true t)) := by
  obtain ⟨x,hg⟩ := (root_portrait h).2
  have he := (penultimate_rays hg).1
  rw [← angle_power,← angle_power]
  intro hh
  obtain ⟨k,hk⟩ := equal_phase_period hh
  have ha : angleAfter m (leftInner α β m) = angleAfter m β + ↑k := by
    simp only [angleAfter,pullAngle,Bool.false_eq_true,ite_false,ite_true,leftInner] at hk ⊢
    calc
      _ = 2^m * (α + (t-α)/2^(m+1)) - 2^m * ((t-β)/2^(m+1)) := by ring
      _ = _ := by rw [hk]; ring
  rw [ha,direction_periodic] at he
  exact one_ne_zero ((direction_norm (angleAfter m β)).symm.trans
    (norm_eq_zero.mpr (by linear_combination he / 2)))

theorem window_injective (h : WakeData α β m w) (hi : i < m+1) :
    InjOn (squareIter i) (closedWindows α β m) := by
  have hf {b b' : Bool} {s t : ℝ} (hs : s ∈ Icc α β) (ht : t ∈ Icc α β)
      (he : squareIter i (direction (pullAngle α β m b s)) =
        squareIter i (direction (pullAngle α β m b' t))) :
      direction (pullAngle α β m b s) = direction (pullAngle α β m b' t) := by
    have hu := square_later he hi.le
    rw [pull_direction h,pull_direction h] at hu
    obtain rfl := gap_injective (root_portrait h).2.choose_spec.upper hs ht hu
    have hb := square_later he (Nat.le_of_lt_succ hi)
    cases b <;> cases b' <;> first | rfl | exact (penultimate_separation h _ hb).elim |
      exact (penultimate_separation h _ hb.symm).elim
  rintro _ (⟨_,⟨s,hs,rfl⟩,rfl⟩|⟨_,⟨s,hs,rfl⟩,rfl⟩)
    _ (⟨_,⟨t,ht,rfl⟩,rfl⟩|⟨_,⟨t,ht,rfl⟩,rfl⟩) he <;> exact hf hs ht he

theorem cantor_injective (h : WakeData α β m w) (hi : i < m+1) :
    InjOn (squareIter i) (angularCantor α β m) :=
  (window_injective h hi).mono fun _ hu => by simpa [squareIter] using hu 0

theorem block_equality (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (hv : v ∈ angularCantor α β m) (k : ℕ) :
    squareIter k u = squareIter k v ↔
      squareIter ((m+1)*(k/(m+1))) u = squareIter ((m+1)*(k/(m+1))) v := by
  have hl := Nat.div_add_mod k (m+1)
  refine ⟨fun he => ?_,fun he => square_later he (by omega)⟩
  apply cantor_injective h (Nat.mod_lt k (Nat.succ_pos m)) (cantor_forward hu _) (cantor_forward hv _)
  rw [← square_comp,← square_comp,hl,he]

/-- The iterate is injective on the common set, with no bound on its
length. This does not claim that the common set is forward invariant. -/
theorem tower_injective {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
    (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) (k : ℕ) :
    InjOn (squareIter k) (⋂ i, levelAngles S i) := by
  have ht : k+1 ≤ p (k+1) := (all_strict h (all_positive h)).id_le (k+1)
  rw [(S k).length] at ht
  exact (cantor_injective (S k).data.wake (show k < (S k).m+1 from ht)).mono
    (iInter_subset (levelAngles S) k)

end LeanLibrary.Tuning
