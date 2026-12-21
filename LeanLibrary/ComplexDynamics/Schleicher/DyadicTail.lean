module

public import LeanLibrary.ComplexDynamics.Schleicher.Chord

/-! A long constant suffix in a periodic angle gives a short companion chord
straddling a dyadic. No shrinking or local connectivity is used. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait LeanLibrary.RationalAttachments
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector p B' θ roots i}
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeComponents
open LeanLibrary.RayPersistence

open LeanLibrary.OutsideGap LeanLibrary.FarAsymptotic LeanLibrary.AngleItinerary
open LeanLibrary.SectorProbe LeanLibrary.ExteriorSector LeanLibrary.OrientedSectors
open LeanLibrary.PeriodicDirections
variable {t s A B'₀ l r' δ' : ℝ} {g : ℂ → ℂ}
open LeanLibrary.WindowPullback LeanLibrary.WindowFrontier LeanLibrary.ExternalApproximants
variable {j k : ℕ} {e f q : ℝ}

private theorem lower_shift (s : ℝ) : direction (s-1) = direction s := by
  simpa [sub_eq_add_neg] using direction_periodic s (-1)

private theorem add_turn (s : ℝ) : direction (s+1) = direction s := by
  simpa using direction_periodic s 1

namespace Chord

private theorem terminal (h : Chord e f) (hu : squareIter (i+1) (direction e) = direction e)
    (hv : squareIter (i+1) (direction f) = direction f) :
    squareIter i (direction f) =
      direction ((f-(e-1))/2) * squareIter i (direction e) := by
  rcases le_total f e with hl|hl
  · apply h.step (s := e-1) (t := f)
    · rw [min_eq_right hl,max_eq_left hl]; exact ⟨le_rfl,by linarith [h.left.2,h.right.1]⟩
    · rw [min_eq_right hl,max_eq_left hl]; exact ⟨by linarith [h.left.2,h.right.1],le_rfl⟩
    · rwa [lower_shift]
    · exact hv
  · rw [show (f-(e-1))/2 = (f-1-e)/2+1 by ring,add_turn]
    apply h.step (s := e) (t := f-1)
    · rw [min_eq_left hl,max_eq_right hl]; exact ⟨by linarith [h.left.1,h.right.2],le_rfl⟩
    · rw [min_eq_left hl,max_eq_right hl]; exact ⟨le_rfl,by linarith [h.left.1,h.right.2]⟩
    · exact hu
    · rwa [lower_shift]

/-- If the left approximation approaches angle zero from below
during the last k steps, its companion approaches from above. -/
theorem companion_tail (h : Chord e f)
    (hu : ∀ i j : ℕ, i+j = n+k → j ≤ k →
      squareIter i (direction e) = direction ((e-1)/2^j))
    (hv : squareIter (n+k) (direction f) = direction f)
    (i j : ℕ) (hij : i+j = n+k) (hj : j ≤ k) :
    squareIter i (direction f) = direction (f/2^j) := by
  induction j generalizing i with
  | zero => simpa [hij] using (show squareIter i (direction f) = direction f by
      rw [show i = n+k by omega,hv])
  | succ j ih =>
    have hv' := ih (i+1) (by omega) (by omega)
    have hu' := hu (i+1) j (by omega) (by omega)
    have he : squareIter i (direction f) =
        direction ((f/2^j-(e-1)/2^j)/2) * squareIter i (direction e) := by
      rcases j.eq_zero_or_pos with rfl|hj'
      · simp only [pow_zero,div_one,lower_shift] at hu' hv' ⊢
        exact h.terminal hu' hv'
      have hd : (1:ℝ) < 2^j := one_lt_pow₀ (by norm_num) hj'.ne'
      have hs : e-1 < (e-1)/2^j := by
        rw [lt_div_iff₀ (by positivity : 0 < (2:ℝ)^j)]
        nlinarith [h.left.2]
      have ht : f/2^j < f := by
        rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^j)]
        nlinarith [h.right.1]
      apply h.step _ _ hu' hv'
      · constructor
        · by_contra! h₁
          exact (h.avoid (i+1) ((e-1)/2^j+1) ⟨by linarith [min_le_left e f],by linarith⟩).1
            (by rw [add_turn,hu'])
        · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith [h.left.2]) (by positivity))
            (le_min h.left.1.le h.right.1.le)
      · constructor
        · exact le_trans (sub_nonpos.mpr (max_le h.left.2.le h.right.2.le))
            (div_nonneg h.right.1.le (by positivity))
        · by_contra! h₁
          exact (h.avoid (i+1) (f/2^j) ⟨h₁,ht.trans_le (le_max_right _ _)⟩).2 hv'.symm
    rw [he,hu i (j+1) hij hj,← angle_product,pow_succ]
    congr 1
    ring

end Chord

private theorem dyadic_tail (ht : squareIter n (direction t) = 1)
    (he : (2:ℝ)^(n+k)*(e-t) = e-1) (i j : ℕ) (hij : i+j = n+k) (hj : j ≤ k) :
    squareIter i (direction e) = direction ((e-1)/2^j) := by
  have ha : direction ((2:ℝ)^i*t) = 1 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    rw [← show angleAfter (n+l) t = (2:ℝ)^(n+l)*t from rfl,angle_power,square_comp,ht]
    simp [squareIter]
  rw [← angle_power,angleAfter,← he,← hij,pow_add,
    show (2:ℝ)^i*2^j*(e-t)/2^j = 2^i*e-2^i*t by field_simp,
    angle_ratio,ha,div_one]

private theorem companion_at_dyadic (h : Chord e f) (ht : squareIter n (direction t) = 1)
    (he : (2:ℝ)^(n+k)*(e-t) = e-1) (hv : squareIter (n+k) (direction f) = direction f)
    (hk : 8*(2:ℝ)^n < 2^k) : (2:ℝ)^(n+k)*(f-t) = f := by
  have hu := dyadic_tail ht he
  have hs := hu n k rfl le_rfl
  have hr := h.companion_tail hu hv n k rfl le_rfl
  have hw : |f-e| ≤ |f/2^k-(e-1)/2^k| := h.shortest n (by
    rw [hs,hr,← angle_product,sub_add_cancel])
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k),
    abs_of_pos (by linarith [h.right.1,h.left.2] : 0 < f-(e-1)),
    le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)] at hw
  have h₀ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hz : |(2:ℝ)^n*(f-e)| < 1/4 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    nlinarith [abs_nonneg (f-e),h.right.2,h.left.1]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  have hm : |(2:ℝ)^n*(f-t)| < 1/2 := by
    have hh : (2:ℝ)^n*(e-t) = (e-1)/2^k := by
      rw [eq_div_iff (by positivity : (2:ℝ)^k ≠ 0),← he,pow_add]
      ring
    have hd : -1/4 < (e-1)/2^k := by
      rw [lt_div_iff₀ (by positivity : 0 < (2:ℝ)^k)]
      linarith [h.left.1]
    have hn : (e-1)/2^k < 0 := div_neg_of_neg_of_pos (by linarith [h.left.2]) (by positivity)
    rw [abs_lt]
    constructor <;> linarith
  have hm' : |f/2^k| < 1/2 := by
    rw [abs_of_pos (div_pos h.right.1 (by positivity)),div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)]
    linarith [h.right.2]
  have hg : direction ((2:ℝ)^n*(f-t)) = direction (f/2^k) := by
    rw [mul_sub,angle_ratio]
    change direction (angleAfter n f) / direction (angleAfter n t) = _
    rw [angle_power,angle_power,ht,div_one,hr]
  have hd : (2:ℝ)^n*(f-t) = f/2^k := by
    rcases lt_trichotomy ((2:ℝ)^n*(f-t)) (f/2^k) with h|h|h
    · exact (arc_end_distinct h (by linarith [(abs_lt.mp hm).1,(abs_lt.mp hm').2]) hg).elim
    · exact h
    · exact (arc_end_distinct h (by linarith [(abs_lt.mp hm).2,(abs_lt.mp hm').1]) hg.symm).elim
  rw [eq_div_iff (by positivity : (2:ℝ)^k ≠ 0)] at hd
  rw [pow_add,mul_right_comm,hd]


private theorem prior_equal (hc : squareIter (i+1) u = u)
    (hd : squareIter (j+1) u = u) : squareIter i u = squareIter j u := by
  calc
    _ = squareIter (j+1+i) u := by rw [square_comp,hd]
    _ = squareIter (i+1+j) u := by rw [show j+1+i = i+1+j by omega]
    _ = _ := by rw [square_comp,hc]

/-- For sufficiently many final digits, the two periodic grid neighbors
of a nonzero dyadic belong to one and the same parameter ray pair. -/
theorem dyadic_grid (ht : t ∈ Ioo (0:ℝ) 1) (hd : squareIter n (direction t) = 1)
    (hk : 8*(2:ℝ)^n < 2^k) (hp : 1 < (2:ℝ)^(n+k)*t) :
    ∃ (Q : Root) (g : Q ≠ cusp) (e f : ℝ), e < t ∧ t < f ∧
      (2:ℝ)^(n+k)*(e-t) = e-1 ∧ (2:ℝ)^(n+k)*(f-t) = f ∧
      gapArc (frame g).a (frame g).b = direction '' Ioo e f ∧
      0 < e ∧ f < 1 ∧ direction e = direction (frame g).a ∧ direction f = direction (frame g).b ∧
      squareIter (frame g).m (direction e) = direction ((e-1)/2) ∧
      squareIter (frame g).m (direction f) = direction (f/2) := by
  have hn : 0 < n+k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    rw [this,pow_zero,one_mul] at hp
    linarith [ht.2]
  let D := (2:ℝ)^(n+k)
  have hD : 0 < D-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')
  let e := (D*t-1)/(D-1)
  have he : 0 < e := div_pos (sub_pos.mpr hp) hD
  have he' : e < t := by
    rw [show e = _ from rfl,div_lt_iff₀ hD]
    linarith [ht.2]
  have hu : (2:ℝ)^(n+k)*(e-t) = e-1 := by
    change D * (e-t) = _
    have hh : e*(D-1) = D*t-1 := div_mul_cancel₀ _ hD.ne'
    linarith
  have hl := dyadic_tail hd hu (n+k) 0 (by omega) (by omega)
  rw [pow_zero,div_one,lower_shift] at hl
  obtain ⟨f,h,hv,Q,g,ho,hg⟩ := companion_ordered ⟨he,he'.trans ht.2⟩ hn hl
  have hf := companion_at_dyadic h hd hu hv hk
  have hf' : t < f := by
    have := mul_pos_iff_of_pos_left (by positivity : 0 < (2:ℝ)^(n+k)) |>.mp
      (hf.symm ▸ h.right.1 : 0 < (2:ℝ)^(n+k)*(f-t))
    linarith
  rw [min_eq_left (he'.trans hf').le,max_eq_right (he'.trans hf').le] at hg
  obtain ⟨ha,hb⟩ := ho (he'.trans hf')
  refine ⟨Q,g,e,f,he',hf',hu,hf,hg,he,h.right.2,ha,hb,?_⟩
  have hc := (root_portrait (frame g).wake).2.choose_spec
  have hk1 : 0 < k := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',pow_zero] at hk
    linarith [one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one] at hj
  have ha' : squareIter ((frame g).m+1) (direction e) = direction e := by
    rw [ha]; exact (period_of_return hc.leftReturn).2
  have hb' : squareIter ((frame g).m+1) (direction f) = direction f := by
    rw [hb]; exact (period_of_return hc.rightReturn).2
  rw [prior_equal ha' (hj ▸ hl : squareIter (j+1) (direction e) = direction e),
    prior_equal hb' (hj ▸ hv : squareIter (j+1) (direction f) = direction f)]
  constructor
  · simpa only [pow_one] using dyadic_tail hd hu j 1 (by omega) hk1
  · simpa only [pow_one] using h.companion_tail (dyadic_tail hd hu) hv j 1 (by omega) hk1

/-- For sufficiently many final digits, the two periodic grid neighbors
of a nonzero dyadic belong to one and the same parameter ray pair. -/
theorem dyadic_neighbors (ht : t ∈ Ioo (0:ℝ) 1) (hd : squareIter n (direction t) = 1)
    (hk : 8*(2:ℝ)^n < 2^k) (hp : 1 < (2:ℝ)^(n+k)*t) :
    ∃ (Q : Root) (g : Q ≠ cusp) (e f : ℝ), e < t ∧ t < f ∧
      (2:ℝ)^(n+k)*(e-t) = e-1 ∧ (2:ℝ)^(n+k)*(f-t) = f ∧
      gapArc (frame g).a (frame g).b = direction '' Ioo e f := by
  obtain ⟨Q,g,e,f,he,hf,hu,hv,hg,_⟩ := dyadic_grid ht hd hk hp
  exact ⟨Q,g,e,f,he,hf,hu,hv,hg⟩

theorem dyadic_wake (ht : t ∈ Ioo (0:ℝ) 1) (hd : squareIter n (direction t) = 1)
    (ho : IsOpen U) (hu : direction t ∈ U) :
    ∃ (Q : Root) (g : Q ≠ cusp), direction t ∈ gapArc (frame g).a (frame g).b ∧
      gapArc (frame g).a (frame g).b ⊆ U ∧ direction (frame g).a ∈ U ∧
      direction (frame g).b ∈ U := by
  have hc : Continuous direction := by unfold direction; fun_prop
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (ho.preimage hc) t hu
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (max (8*(2:ℝ)^n) (max (1/t) (2/ε))) (by norm_num : (1:ℝ) < 2)
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k ≤ n+k by omega)
  obtain ⟨hp,hr⟩ := max_lt_iff.mp ((max_lt_iff.mp hk).2.trans_le h₀)
  rw [div_lt_iff₀ ht.1] at hp
  rw [div_lt_iff₀ hε] at hr
  obtain ⟨Q,g,e,f,he,hf,hs,ht',hg⟩ := dyadic_neighbors ht hd (max_lt_iff.mp hk).1 hp
  have hD : (2:ℝ)^(n+k) > 2 := by
    linarith [(max_lt_iff.mp hk).1,one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)]
  have hw : f-e < ε := by
    have : ((2:ℝ)^(n+k)-1)*(f-e) = 1 := by linarith
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (2:ℝ)^(n+k)-1)
    nlinarith
  have hsub : direction '' Icc e f ⊆ U := by
    rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩
    apply hball (a := s)
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hl : closure (gapArc (frame g).a (frame g).b) ⊆ U := by
    rw [hg]
    exact (closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image hc).isClosed).trans hsub
  have hw' := (root_portrait (frame g).wake).2.choose_spec
  have hmem : direction '' Icc (frame g).a (frame g).b ⊆ U := by
    rw [← closure_Ioo hw'.lower.ne]
    exact (image_closure_subset_closure_image hc).trans hl
  refine ⟨Q,g,by rw [hg]; exact ⟨t,⟨he,hf⟩,rfl⟩,subset_closure.trans hl,?_,?_⟩
  · exact hmem (mem_image_of_mem _ (left_mem_Icc.mpr hw'.lower.le))
  · exact hmem (mem_image_of_mem _ (right_mem_Icc.mpr hw'.lower.le))

end LeanLibrary.Schleicher
