module

public import LeanLibrary.ComplexDynamics.Surgery.Result

/-! A local degree criterion in the plane. Isolated positive local
indices force coverage, even if the map is only continuous at the
limiting fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.LogSeparation LeanLibrary.WindowLogarithm
open LeanLibrary.DynamicalRays
open scoped Topology

namespace LocalDegree

variable {f g l : ℂ → ℂ} {a b c x y z : ℂ} {r s R : ℝ} {n : ℕ} {S : Set ℂ}

/-- Index n on a set, expressed without choosing any angular branch
on the entire punctured plane. -/
def Index (f : ℂ → ℂ) (S : Set ℂ) (x : ℂ) (n : ℕ) : Prop :=
  ∃ l : ℂ → ℂ, ContinuousOn l S ∧ ∀ z ∈ S, f z = exp (l z) * (z-x)^n

def Positive (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∃ n > 0, Index f (ball x r \ {x}) x n

theorem ball_log (hr : 0 < r) (hf : ContinuousOn f (ball c r))
    (hne : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ l, ContinuousOn l (ball c r) ∧ ∀ z ∈ ball c r, exp (l z) = f z := by
  have := (convex_ball c r).contractibleSpace ⟨c,mem_ball_self hr⟩
  have hn : (0:ℂ) ∉ f '' ball c r := by
    rintro ⟨z,hz,he⟩
    exact hne _ hz he
  obtain ⟨l,hl,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (by change SimplyConnectedSpace (ball c r); infer_instance) isOpen_ball hf hn
  exact ⟨l,hl,fun _ hz => he hz⟩

theorem Index.unique (hr : 0 < r) {m : ℕ}
    (h : Index f (sphere c r) c n) (h' : Index f (sphere c r) c m) : n = m := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨u,hu,hu'⟩ := h'
  obtain ⟨L,hL,hL'⟩ := extend_log isClosed_sphere hl
  obtain ⟨U,hU,hU'⟩ := extend_log isClosed_sphere hu
  obtain ⟨hc,hp⟩ := circle_loop c r
  let q := windingCircle c r
  have hs (t) : q t ∈ sphere c r := by
    simp [q,windingCircle,direction_norm,abs_of_pos hr]
  let a := fun t => Complex.log (r:ℂ) + turnExponent t
  have ha : Continuous a := by unfold a turnExponent; fun_prop
  have hh (t) : exp (a t) = q t - c := by
    unfold a
    rw [Complex.exp_add,Complex.exp_log (ofReal_ne_zero.mpr hr.ne')]
    simp only [q,windingCircle,add_sub_cancel_left]
    rfl
  have heq := log_difference (zero_le_one : (0:ℝ) ≤ 1)
    ((hL.comp hc).add (ha.const_mul (n:ℂ))) ((hU.comp hc).add (ha.const_mul (m:ℂ))) (by
      intro t _
      change exp (L (q t) + n * a t) = exp (U (q t) + m * a t)
      rw [hL' (hs t),hU' (hs t),exp_add,exp_add,exp_nat_mul,exp_nat_mul,hh,
        ← he _ (hs t),← hu' _ (hs t)])
  change L (q 1) + n*a 1 - (L (q 0) + n*a 0) =
    U (q 1) + m*a 1 - (U (q 0) + m*a 0) at heq
  have hp' : q 1 = q 0 := hp
  rw [hp'] at heq
  have hn : (n:ℂ) = m := by
    apply mul_right_cancel₀ turn_nonzero
    unfold a at heq
    linear_combination heq
  exact_mod_cast hn

theorem Positive.divide (h : Positive f y) (hne : y ≠ x) (n : ℕ)
    (he : ∀ᶠ z in 𝓝 y, g z = f z / (z-x)^n) : Positive g y := by
  obtain ⟨r,hr,m,hm,l,hl,hl'⟩ := h
  obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (he.and ((eventually_ne_nhds hne).and (ball_mem_nhds y hr)))
  obtain ⟨u,hu,hu'⟩ := ball_log (f:=fun z => z-x) hs (by fun_prop)
    (fun z hz => sub_ne_zero.mpr (hh z hz).2.1)
  have hi : ball y s \ {y} ⊆ ball y r \ {y} := fun z hz => ⟨(hh z hz.1).2.2,hz.2⟩
  refine ⟨s,hs,m,hm,fun z => l z - n * u z,
    (hl.mono hi).sub (continuousOn_const.mul (hu.mono sdiff_subset)),?_⟩
  intro z hz
  rw [(hh z hz.1).1,hl' z (hi hz),exp_sub,exp_nat_mul,hu' _ hz.1]
  ring

/-- Fill a small disk after extracting the local power. Only the
logarithm on its boundary needs to be extended. -/
theorem remove (hf : ContinuousOn f (ball c R)) (h : Positive f x)
    (hx : x ∈ ball c r) :
    ∃ (n : ℕ) (g : ℂ → ℂ), 0 < n ∧ ContinuousOn g (ball c R) ∧
      (∀ z, g z = 0 ↔ f z = 0 ∧ z ≠ x) ∧
      (∀ z ∈ sphere c r, f z = g z * (z-x)^n) ∧
      ∀ z, g z = 0 → Positive f z → Positive g z := by
  classical
  obtain ⟨t,ht,n,hn,l,hl,he⟩ := h
  obtain ⟨s,hs,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds x ht) (isOpen_ball.mem_nhds hx))
  have hs' (z) (hz : z ∈ sphere x s) : z ∈ ball x t \ {x} :=
    ⟨(hi (sphere_subset_closedBall hz)).1,fun h => hs.ne
      ((dist_self x).symm.trans (by simpa only [mem_singleton_iff.mp h] using mem_sphere.mp hz))⟩
  obtain ⟨L,hL,hL'⟩ := extend_log isClosed_sphere (hl.mono (fun _ hz => hs' _ hz))
  let g := (ball x s).piecewise (fun z => exp (L z)) (fun z => f z / (z-x)^n)
  have heq (z) : g z = 0 ↔ f z = 0 ∧ z ≠ x := by
    by_cases hz : z ∈ ball x s
    · have hne (hne : z ≠ x) : f z ≠ 0 := by
        rw [he _ ⟨(hi (ball_subset_closedBall hz)).1,hne⟩]
        exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (sub_ne_zero.mpr hne))
      rw [show g z = exp (L z) from piecewise_eq_of_mem _ _ _ hz]
      exact iff_of_false (exp_ne_zero _) (fun hh => hne hh.2 hh.1)
    have hne : z ≠ x := fun h => hz (h.symm ▸ mem_ball_self hs)
    unfold g
    rw [piecewise_eq_of_notMem _ _ _ hz]
    simp [hne,pow_ne_zero n (sub_ne_zero.mpr hne)]
  refine ⟨n,g,hn,?_,heq,?_,?_⟩
  · apply ContinuousOn.piecewise
    · rintro z ⟨_,hz⟩
      rw [frontier_ball x hs.ne'] at hz
      rw [hL' hz,he _ (hs' z hz),mul_div_cancel_right₀ _ (pow_ne_zero _
        (sub_ne_zero.mpr (hs' z hz).2))]
    · exact hL.cexp.continuousOn
    · refine (hf.mono inter_subset_left).div (by fun_prop) ?_
      intro z hz
      have hh := hz.2
      rw [isOpen_ball.isClosed_compl.closure_eq] at hh
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hh (h.symm ▸ mem_ball_self hs)))
  · intro z hz
    have hu : z ∉ ball x s := fun ha => (mem_ball.mp (hi (ball_subset_closedBall ha)).2).ne
      (mem_sphere.mp hz)
    have hne : z ≠ x := fun h => hu (h.symm ▸ mem_ball_self hs)
    unfold g
    rw [piecewise_eq_of_notMem _ _ _ hu,div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
  intro z hz hp
  obtain ⟨ha,hne⟩ := (heq z).mp hz
  have hh : z ∉ closedBall x s := by
    intro hh
    rw [he _ ⟨(hi hh).1,hne⟩] at ha
    exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (sub_ne_zero.mpr hne)) ha
  apply hp.divide hne n
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hh] with w hw
  exact piecewise_eq_of_notMem _ _ _ (fun h => hw (ball_subset_closedBall h))

theorem Index.restore {m : ℕ} (h : Index g (sphere c r) c m) (hx : x ∈ ball c r)
    (he : ∀ z ∈ sphere c r, f z = g z * (z-x)^n) : Index f (sphere c r) c (m+n) := by
  obtain ⟨l,hl,hl'⟩ := h
  have hr := dist_nonneg.trans_lt (mem_ball.mp hx)
  have hn (z) (hz : z ∈ sphere c r) : z-c ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp ((mem_sphere.mp hz).symm ▸ hr))
  let q := fun z => 1 + (c-x)/(z-c)
  have hs (z) (hz : z ∈ sphere c r) : q z ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div,← dist_eq_norm,← dist_eq_norm,mem_sphere.mp hz,dist_comm,div_lt_one hr]
    exact hx
  have hq : ContinuousOn q (sphere c r) := continuousOn_const.add
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) hn)
  refine ⟨fun z => l z + n * Complex.log (q z),hl.add
    (continuousOn_const.mul (hq.clog hs)),?_⟩
  intro z hz
  have hq' : z-x = q z * (z-c) := by unfold q; rw [add_mul,div_mul_cancel₀ _ (hn _ hz)]; ring
  rw [he z hz,hl' z hz,exp_add,exp_nat_mul,exp_log (slitPlane_ne_zero (hs z hz)),hq',mul_pow,pow_add]
  ring

/-- Additivity for continuous maps with positive isolated indices. -/
theorem sum (hr : 0 < r) (hr' : r < R) (hf : ContinuousOn f (ball c R))
    (hS : S.Finite) (hi : S ⊆ ball c r)
    (hz : ∀ z ∈ ball c R, f z = 0 ↔ z ∈ S) (hp : ∀ z ∈ S, Positive f z) :
    ∃ n, (S.Nonempty → 0 < n) ∧ Index f (sphere c r) c n := by
  classical
  induction S, hS using Set.Finite.induction_on generalizing f with
  | empty =>
    obtain ⟨l,hl,he⟩ := ball_log (hr.trans hr') hf (fun z h ha => (hz z h).mp ha)
    have hm : sphere c r ⊆ ball c R := sphere_subset_closedBall.trans (closedBall_subset_ball hr')
    exact ⟨0,fun h => h.elim fun _ h => h.elim,l,hl.mono hm,fun z h => by simp [he _ (hm h)]⟩
  | @insert x S hx hS ih =>
    have hx' : x ∈ insert x S := mem_insert x S
    obtain ⟨n,g,hn,hg,he,hb,hp'⟩ := remove hf (hp x hx') (hi hx')
    have heq (z) (h : z ∈ ball c R) : g z = 0 ↔ z ∈ S := by
      rw [he,hz z h,mem_insert_iff]
      exact ⟨fun hh => hh.1.resolve_left hh.2,fun hh => ⟨Or.inr hh,fun h => hx (h ▸ hh)⟩⟩
    have hs : S ⊆ ball c r := (subset_insert _ _).trans hi
    obtain ⟨m,_,hm⟩ := ih hg hs heq (fun z h => hp' _
      ((heq _ (ball_subset_ball hr'.le (hs h))).mpr h) (hp _ (mem_insert_of_mem _ h)))
    exact ⟨m+n,fun _ => by omega,hm.restore (hi hx') hb⟩

theorem Positive.isolated (h : Positive f x) : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
  obtain ⟨r,hr,n,_,l,_,he⟩ := h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),self_mem_nhdsWithin]
    with z hz hn
  rw [he _ ⟨hz,hn⟩]
  exact mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (sub_ne_zero.mpr hn))

theorem positive_finite (hf : ContinuousOn f (closedBall c R))
    (hp : ∀ z ∈ closedBall c R, f z = 0 → Positive f z) :
    (closedBall c R ∩ f ⁻¹' {0}).Finite := by
  have hk : IsCompact (closedBall c R ∩ f ⁻¹' {0}) := (isCompact_closedBall c R).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  by_contra hn
  obtain ⟨z,hz,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hn hk (Subset.refl _)
  obtain ⟨w,hw,hn⟩ := ((accPt_iff_frequently_nhdsNE.mp ha).and_eventually
    (hp z hz.1 hz.2).isolated).exists
  exact hn hw.2

theorem zero_index_of_omission (hR : 0 < R) (hr : r < R) (hf : ContinuousOn f (ball c R))
    (ho : b ∉ f '' ball c R) (hb : ∀ z ∈ sphere c r, ‖b-a‖ < ‖f z - b‖) :
    Index (fun z => f z - a) (sphere c r) c 0 := by
  have hn (z) (hz : z ∈ ball c R) : f z - b ≠ 0 :=
    sub_ne_zero.mpr fun he => ho ⟨z,hz,he⟩
  have hg := hf.sub (continuousOn_const (c:=b))
  obtain ⟨l,hl,he⟩ := ball_log (f:=fun z => f z - b) hR hg hn
  let q := fun z => 1 + (b-a)/(f z-b)
  have hi : sphere c r ⊆ ball c R := sphere_subset_closedBall.trans (closedBall_subset_ball hr)
  have hs (z) (hz : z ∈ sphere c r) : q z ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hn z (hi hz)))]
    exact hb z hz
  have hq : ContinuousOn q (sphere c r) := continuousOn_const.add
    (continuousOn_const.div (hg.mono hi) (fun z hz => hn _ (hi hz)))
  refine ⟨fun z => l z + Complex.log (q z),(hl.mono hi).add (hq.clog hs),?_⟩
  intro z hz
  rw [exp_add,exp_log (slitPlane_ne_zero (hs z hz)),he _ (hi hz),pow_zero,mul_one]
  unfold q
  rw [mul_add,mul_div_cancel₀ _ (hn _ (hi hz))]
  ring

/-- A positive fiber inside a smaller disk forces all sufficiently
close values. No differentiability is used outside that fiber. -/
theorem covers (hr : 0 < r) (hr' : r < R) (hf : ContinuousOn f (closedBall c R))
    (hi : ∀ z ∈ closedBall c R, f z = a → z ∈ ball c r)
    (hp : ∀ z ∈ closedBall c R, f z = a → Positive (fun t => f t - a) z)
    (ha : a ∈ f '' ball c R) (hb : ∀ z ∈ sphere c r, ‖b-a‖ < ‖f z-b‖) :
    b ∈ f '' ball c R := by
  let g := fun t => f t - a
  have hg : ContinuousOn g (closedBall c R) := hf.sub continuousOn_const
  have hpos (z) (hz : z ∈ closedBall c R) (he : g z = 0) := hp z hz (sub_eq_zero.mp he)
  obtain ⟨n,hn,he⟩ := sum hr hr' (hg.mono ball_subset_closedBall) (positive_finite hg hpos)
    (fun z hz => hi z hz.1 (sub_eq_zero.mp hz.2))
    (fun z hz => ⟨fun h => ⟨ball_subset_closedBall hz,h⟩,fun h => h.2⟩)
    (fun z hz => hpos z hz.1 hz.2)
  by_contra ho
  obtain ⟨z,hz,hz'⟩ := ha
  have hne := hn ⟨z,ball_subset_closedBall hz,sub_eq_zero.mpr hz'⟩
  exact hne.ne' (he.unique hr (zero_index_of_omission (hr.trans hr') hr'
    (hf.mono ball_subset_closedBall) ho hb))

/-- If an isolated fiber point is approached by points whose entire
nearby fibers have positive local indices, its every neighborhood maps
onto a neighborhood. The index at the limiting point need not be known. -/
theorem neighborhood {E U : Set ℂ} (hS : S ∈ 𝓝 c) (hf : ContinuousOn f S)
    (hi : ∀ᶠ z in 𝓝[≠] c, f z ≠ f c)
    (ha : ∃ᶠ z in 𝓝 c, f z ∈ E)
    (hp : ∀ z ∈ S, f z ∈ E → Positive (fun t => f t - f z) z)
    (hu : U ∈ 𝓝 c) : f '' U ∈ 𝓝 (f c) := by
  have hh : ∀ᶠ z in 𝓝 c, z ≠ c → f z ≠ f c :=
    eventually_nhdsWithin_iff.mp hi
  obtain ⟨R,hR,hI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hS hu) hh)
  obtain ⟨r,hr,hr'⟩ := exists_between hR
  let K := closedBall c R \ ball c r
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hsub : closedBall c R ⊆ S := fun _ hz => (hI hz).1.1
  have hne : f c ∉ f '' K := by
    rintro ⟨z,hz,he⟩
    exact (hI hz.1).2 (fun h => hz.2 (h.symm ▸ mem_ball_self hr)) he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    ((hk.image_of_continuousOn (hf.mono (sdiff_subset.trans hsub))).isClosed.isOpen_compl.mem_nhds hne)
  have he (z) (hz : z ∈ K) : δ ≤ dist (f z) (f c) :=
    le_of_not_gt fun h => hd (mem_ball.mpr h) (mem_image_of_mem f hz)
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨x,hx,hx',h₁⟩ := (ha.and_eventually (Eventually.and (ball_mem_nhds c hR)
    ((hf.continuousAt hS).eventually (ball_mem_nhds (f c) hd')))).exists
  have h₂ := mem_ball.mp h₁
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ/4,hd',fun b hb => image_mono
    (show ball c R ⊆ U from fun _ hz => (hI (ball_subset_closedBall hz)).1.2) ?_⟩
  apply covers (a:=f x) hr hr' (hf.mono hsub) _ _ ⟨x,hx',rfl⟩
  · intro z hz
    have hh' : z ∈ K := ⟨sphere_subset_closedBall.trans (closedBall_subset_closedBall hr'.le) hz,
      fun h => (mem_ball.mp h).ne (mem_sphere.mp hz)⟩
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith [dist_triangle_right b (f x) (f c),dist_triangle (f z) b (f c),
      he z hh',mem_ball.mp hb]
  · intro z hz hz'
    by_contra hn
    rw [← hz'] at h₂
    linarith [he z ⟨hz,hn⟩]
  intro z hz hz'
  rw [← hz']
  exact hp _ (hsub hz) (hz'.symm ▸ hx)

end LocalDegree

end LeanLibrary.Tuning
