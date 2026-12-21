module

public import LeanLibrary.ComplexDynamics.Schleicher.FiberBoundary

/-! A primary characteristic pair crossing the half-turn has period two. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ExternalEscape
open LeanLibrary.Tuning LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.GapComponent LeanLibrary.GapParameters
open LeanLibrary.RayExceptions LeanLibrary.FreeComponents LeanLibrary.ItineraryCriterion
open LeanLibrary.AngleItinerary LeanLibrary.FarAsymptotic

variable {x u w : ℂ} {α β : ℝ} {m : ℕ}

private theorem real_period (h : periodicDirection (m+1) u)
    (hn : u ≠ 1) (ha : ∀ j : ℕ, (squareIter j u)^2 ≠ -1)
    (hi : sameItinerary (-1) u (u^2)) : squareIter 2 u = u := by
  let s := fun j => (squareIter j u).re
  have he (j : ℕ) : angularRoot (-1) (squareIter j u) = angularRoot (-1) u := by
    induction j with
    | zero => simp [squareIter]
    | succ j ih => rw [← CriticalRay.shift,← hi j,ih]
  have hw : ‖(-1:ℂ)‖ = 1 := by simp
  have hu (j : ℕ) : ‖squareIter j u‖ = 1 := by simp [squareIter,norm_pow,h.1]
  have hs (j : ℕ) : 0 < (squareIter j u * angularRoot (-1) u).re := by
    rw [← he j]
    exact angular_root_positive (hu j) (root_target hw (hu j) (ha j))
  have hs0 (z : ℂ) (hz : ‖z‖ = 1) : z.re*z.re + z.im*z.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,hz,one_pow]
  have hrec (j : ℕ) : s (j+1) = 2*s j^2-1 := by
    have e : squareIter (j+1) u = (squareIter j u)^2 := by rw [squareIter,pow_succ,pow_mul]; rfl
    unfold s
    rw [e,pow_two,mul_re]
    linarith [hs0 _ (hu j)]
  have hp : s (m+1) = s 0 := by simp [s,h.2,show squareIter 0 u = u by simp [squareIter]]
  have ha' : angularRoot (-1) u ^ 2 = 1 ^ 2 := by rw [angular_root_sq hw h.1]; simp
  have hz : s 0 = u.re := by simp [s,squareIter]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha' with hr|hr
  · have hpos (j : ℕ) : 0 < s j := by simpa [hr,s] using hs j
    have ham : Antitone s := by
      apply antitone_nat_of_succ_le
      intro j
      have hle : s j ≤ 1 := (re_le_norm _).trans_eq (hu j)
      rw [hrec]
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (hpos j).le]
    have hb : s 0 ≤ s (0+1) := hp ▸ ham (show 0+1 ≤ m+1 by omega)
    rw [hrec] at hb
    have h1 : u.re = 1 := by
      have hle := (re_le_norm u).trans_eq h.1
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ u.re by rw [← hz]; exact (hpos 0).le)]
    exact (hn (Complex.ext (by simpa using h1) (by simp; nlinarith [hs0 _ h.1]))).elim
  · have hneg (j : ℕ) : s j < 0 := by simpa [hr,s] using hs j
    have hd (j : ℕ) : |s (j+1)+1/2| = (1-2*s j)*|s j+1/2| := by
      rw [hrec,show 2*s j^2-1+1/2 = -((1-2*s j)*(s j+1/2)) by ring,abs_neg,abs_mul,
        abs_of_pos (show 0 < 1-2*s j by linarith [hneg j])]
    have hm : Monotone (fun j => |s j+1/2|) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [hd]
      nlinarith [abs_nonneg (s j+1/2),hneg j]
    have hb := hm (show 0+1 ≤ m+1 by omega)
    dsimp only at hb
    rw [hp,hd] at hb
    have hl : |s 0+1/2| = 0 := by nlinarith [hneg 0,abs_nonneg (s 0+1/2)]
    have hl' : u.re+1/2 = 0 := hz ▸ abs_eq_zero.mp hl
    have h3 : u^2+u+1 = 0 := by
      apply Complex.ext <;> simp [pow_two] <;> nlinarith [hs0 _ h.1, congrArg (· * u.im) hl']
    change u^4 = u
    linear_combination (u^2-u)*h3

/-- A primary wake of period greater than two has both external
directions in the same binary half. At the half-turn a fixed vertex
would force the whole doubling orbit into a single open half-plane. -/
theorem primary_bits (hw : WakeData α β m w) (ho : x ∈ openWake α β w)
    (hf : x.quadraticMap (wakeMark α x) = wakeMark α x) (hm : 2 < m+1) :
    circleBit (direction α) = circleBit (direction β) := by
  obtain ⟨c,z,g,hg,hr⟩ := hw.witness
  refine constant_bit (f := id) continuousOn_id ?_ (left_mem_Icc.mpr hg.lower.le)
    (right_mem_Icc.mpr hg.lower.le)
  intro t ht hd
  rw [id,angle_double] at hd
  have hn := zero_off_arc hw ht
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans (one_pow 2).symm)).resolve_left hn
  have hd' := dyadic_off_cantor hw (n := 1) (u := direction t) (by simpa [squareIter] using hd)
  have hi : (-1:ℂ) ∈ gapArc α β := by
    refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
    · intro h
      exact hd' (endpoint_cantor hw (Or.inl (congrArg direction h.symm)))
    · intro h
      exact hd' (endpoint_cantor hw (Or.inr (congrArg direction h)))
  obtain ⟨hk,hu,hp⟩ := cut_directions hw
  obtain ⟨h0,h1⟩ := gap_excludes hg hi
  have hx := ((wake_pair_iff hw).mp ho).1
  have hv := hk.system.2 hu
  have hh : MapsTo (parameterRay (-1)) (Ioi 0) (freePart (gapAngles α β m) x) := by
    intro s hs
    apply wake_piece hw ho
    rw [wake_identification hg hr hw.left hw.right]
    exact whole_window hg hr ⟨_,hi,s,hs,rfl⟩
  have h2 := (return_by_pair hk hu hx 1).mp (by exact hf)
  have hit := (itinerary_iff hk hx (Nat.succ_pos m) hu hv (hp _ hu).2 (hp _ hv).2 h0 h1 hh).mp
    (by simpa [squareIter] using h2)
  apply hg.first 2 (by decide) (by omega)
  rw [angle_power]
  refine real_period (hp _ hu) (zero_off_arc hw (left_mem_Icc.mpr hg.lower.le)) ?_ hit
  intro j hj
  apply h1
  rw [← hj,← square_succ]
  exact LeanLibrary.FreePeriodicReturn.angle_iterate hk.system hu _


end LeanLibrary.Schleicher
