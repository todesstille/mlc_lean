module

public import LeanLibrary.ComplexDynamics.Tuning.NoEarlyMerge

/-! Exact multiplicity of a finite angular congruence with a marked itinerary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

variable {w u v z : ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem unique_prepend (h : WakeData α β m w) (hv : v ∈ angularCantor α β m)
    (s : Fin N → Bool) :
    ∃! u, u ∈ angularCantor α β m ∧ squareIter ((m+1)*N) u = v ∧ digits α β m N u = s := by
  obtain ⟨t,ht,he⟩ := orbit_in_arc h hv 0
  change v = direction t at he
  subst v
  let a := direction (pullWord α β m s t)
  obtain ⟨ha,hb⟩ := (word_trace (u:=a) h s ht).mp rfl
  rw [iter_squareIter] at ha
  refine ⟨a,⟨?_,ha,funext fun i => read_digit h (hb i)⟩,?_⟩
  · intro j
    by_cases hj : j < N
    · have hh := hb ⟨j,hj⟩
      rw [← iter_squareIter]
      cases he : s ⟨j,hj⟩ <;> rw [he] at hh
      · exact Or.inl hh
      · exact Or.inr hh
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [Nat.mul_add,square_comp,ha]
    exact hv k
  · rintro u ⟨hu,hh,hd⟩
    refine (word_trace h s ht).mpr ⟨by rw [iter_squareIter,hh],?_⟩
    intro i
    have hc := hu i
    rw [← iter_squareIter] at hc
    rw [← hd]
    unfold digits
    rcases hc with hc|hc <;> rw [read_digit h hc] <;> assumption

def angularFiber (α β : ℝ) (m k : ℕ) (v : ℂ) :=
  {u ∈ angularCantor α β m | squareIter k u = v}

theorem angular_fiber_words (h : WakeData α β m w)
    (hv : (angularFiber α β m k v).Nonempty) :
    BijOn (digits α β m (k/(m+1))) (angularFiber α β m k v) univ := by
  obtain ⟨z,hz,rfl⟩ := hv
  have hw := cantor_forward hz (k/(m+1))
  refine ⟨fun _ _ => mem_univ _,?_,?_⟩
  · rintro u ⟨hu,hu'⟩ y ⟨hy,hy'⟩ he
    exact (unique_prepend h hw _).unique ⟨hu,(block_equality h hu hz k).mp hu',he⟩
      ⟨hy,(block_equality h hy hz k).mp hy',rfl⟩
  intro s _
  obtain ⟨u,⟨hu,he,hs⟩,_⟩ := unique_prepend h hw s
  exact ⟨u,⟨hu,(block_equality h hu hz k).mpr he⟩,hs⟩

/-- Count all compatible angles when the terminal direction is attainable.
A partial final return creates no extra choices. -/
theorem angular_fiber_count (h : WakeData α β m w) (hv : (angularFiber α β m k v).Nonempty) :
    (angularFiber α β m k v).ncard = 2^(k/(m+1)) := by
  rw [(angular_fiber_words h hv).ncard_eq,ncard_univ,Nat.card_fun]
  simp

theorem digits_determine (h : WakeData α β m w) (hu : u ∈ angularCantor α β m)
    (hv : v ∈ angularCantor α β m) (he : squareIter k u = squareIter k v)
    (hd : digits α β m (k/(m+1)) u = digits α β m (k/(m+1)) v) : u = v :=
  (angular_fiber_words (k:=k) (v:=squareIter k v) h ⟨v,hv,rfl⟩).injOn ⟨hu,he⟩ ⟨hv,rfl⟩ hd

end LeanLibrary.Tuning
