module

public import LeanLibrary.ComplexDynamics.EscapePaths.LongTrack

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

structure TrackTube (a : ℂ) (r : ℝ) (length : ℕ → ℝ)
    (Z : ℕ → ℝ → ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) : Prop where
  pos : 0 < r
  growing : Tendsto length atTop atTop
  hol : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (length n),
    AnalyticOnNhd ℂ (Z n x) (closedBall a (2*r))
  joint : ∀ᶠ n in atTop, ContinuousOn (uncurry (Z n)) (Icc 0 (length n) ×ˢ closedBall a r)
  out : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (length n), ∀ z ∈ closedBall a r, Z n x z ∈ E n z

theorem TrackTube.joint_stretch (h : TrackTube a r length Z E) :
    ∀ᶠ n in atTop, ContinuousOn (uncurry (stretch length Z n)) (univ ×ˢ closedBall a r) := by
  filter_upwards [h.joint,h.growing.eventually (eventually_gt_atTop 0)] with n hn hd
  exact hn.comp (((travel_cont hd).comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => ⟨travel_range hd p.1,hp.2⟩)

theorem TrackTube.out_stretch (h : TrackTube a r length Z E) :
    ∀ᶠ n in atTop, ∀ t, ∀ z ∈ closedBall a r, stretch length Z n t z ∈ E n z := by
  filter_upwards [h.out,h.growing.eventually (eventually_gt_atTop 0)]
    with n hn hd t using hn _ (travel_range hd t)

theorem TrackTube.middle (h : TrackTube a r length Z E)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 (length n), ∀ z ∈ closedBall a (2*r),
      ‖Z n x z - c‖ ≤ δ*r/8) : Middle E a c r δ (stretch length Z) := by
  refine ⟨?_,h.joint_stretch,?_,h.out_stretch⟩
  · filter_upwards [h.hol,h.growing.eventually (eventually_gt_atTop 0)]
      with n hn hd t using hn _ (travel_range hd t)
  · filter_upwards [hs,h.growing.eventually (eventually_gt_atTop 0)]
      with n hn hd t using hn _ (travel_range hd t)

theorem TrackTube.near (h : TrackTube a r length Z E)
    (hl : LongTrack a c length Z leftEnd rightEnd) :
    NearPath a (joinedEnds leftEnd rightEnd c) (stretch length Z) ∧
      ∀ᶠ p in nearby a, ∀ t, stretch length Z p.1 t p.2 ∈ E p.1 p.2 := by
  have hd := h.growing.eventually (eventually_gt_atTop 0)
  have hr := closedBall_mem_nhds a h.pos
  refine ⟨⟨?_,?_,⟨r,h.pos,?_⟩,fun _ => hl.uniform⟩,?_⟩
  · have hu : TendstoUniformly (fun n t => stretch length Z n t a)
        (joinedEnds leftEnd rightEnd c) atTop := by
      refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
      have ht : Tendsto (fun n : ℕ => (n,a)) atTop (nearby a) :=
        tendsto_id.prodMk tendsto_const_nhds
      filter_upwards [ht.eventually (hl.uniform (half_pos hε))] with n hn t
      rw [dist_comm,dist_eq_norm]
      exact (hn t).trans_lt (half_lt_self hε)
    apply hu.continuous
    apply Eventually.frequently
    filter_upwards [h.joint_stretch] with n hn
    exact hn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun t => ⟨mem_univ t,mem_closedBall_self h.pos.le⟩)
  · refine eventually_prod_iff.mpr ⟨_,h.hol.and hd,_,hr,?_⟩
    intro n hn z hz t
    exact hn.1 _ (travel_range hn.2 t) z (closedBall_subset_closedBall
      (by linarith [h.pos]) hz)
  · exact h.joint_stretch.mono fun _ hn => hn.mono (prod_mono_right ball_subset_closedBall)
  · exact eventually_prod_iff.mpr ⟨_,h.out_stretch,_,hr,fun {_} hn {_} hz t => hn t _ hz⟩

end LeanLibrary.EscapePaths
