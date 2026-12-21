module

public import LeanLibrary.ComplexDynamics.PrimaryExitLimit.Limits

/-! PrimaryExitLimit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryExitLimit

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {S : Set ℂ} {F : ℂ → ℂ} {M : ℕ}

theorem reindex {p : ℕ → ℕ} (ha : alternative d q M m) (hp : Tendsto p atTop atTop) :
    alternative (d ∘ p) (q ∘ p) M m := by
  intro j hj
  rcases ha j hj with ⟨r,hr,hl,hs,hh⟩|⟨he,h⟩
  · exact Or.inl ⟨r ∘ p,hr.comp hp,hl.comp hp,hs.comp hp,hp.eventually hh⟩
  exact Or.inr ⟨he,h.comp hp⟩

theorem reach {n p : ℕ} {a : ℝ} {c : ℂ} (ha : 0 < a)
    (he : c = parameterRay (labelAt p m) a)
    (hl : 1/TransitWindow.factor n M ≤ a) (hh : a ≤ 1/TransitWindow.factor n 1) :
    ∃ A : J → ℂ, Continuous A ∧ (∀ s, A s ∈ closedBall 0 (4*Real.exp 1)) ∧
      A 0 = c ∧ TransitWindow.factor n 1 * potential c (A 1) = 1 ∧
      ∀ s, 1/TransitWindow.factor n M ≤ potential c (A s) ∧
        potential c (A s) ≤ 1/TransitWindow.factor n 1 ∧
        ∃ b : ℝ, potential c 0 < b ∧ A s = upperRay c (labelAt p m) b := by
  have hn : ‖labelAt p m‖ = 1 := direction_norm _
  have hx := critical_on_ray hn ha
  rw [← he] at hx
  let r := Path.segment a (1/TransitWindow.factor n 1)
  have hr (s : J) : r s ∈ Icc a (1/TransitWindow.factor n 1) :=
    RayCutTest.segment_time hh s
  have hu (s : J) := hx.1.trans_le (hr s).1
  refine ⟨upperRay c (labelAt p m) ∘ r,
    (upper_tail_continuous hn hx.1).comp_continuous r.continuous (fun s => (hr s).1),
    ?_,by rw [comp_apply,r.source,hx.2],?_,?_⟩
  · intro s
    rw [mem_closedBall,dist_zero_right,comp_apply,← real_point _ _ one_pos]
    have hd : ((1*(r s-potential c 0):ℝ):ℂ) ∈ half := by
      simpa [half] using sub_pos.mpr (hu s)
    apply (growth hn one_pos hd).trans
    have hh' := (hr s).2.trans (div_le_self zero_le_one (one_factor n 1))
    simp only [one_mul,ofReal_re,div_one,add_sub_cancel]
    gcongr
  · rw [comp_apply,upper_height hn (hu 1),r.target,mul_div_cancel₀ _ (pos_factor _ _).ne']
  · intro s
    rw [comp_apply,upper_height hn (hu s)]
    exact ⟨hl.trans (hr s).1,(hr s).2,_,hu s,rfl⟩

/-- On either exact primary ray, bounded phases, a growing period
mismatch and a finite lower exponent cannot coexist. -/
theorem impossible (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hq : Tendsto q atTop atTop) (ha : alternative d q M m)
    (hg : Tendsto (fun i => TransitWindow.factor (d i) 1 * ρ i) atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, 0 < ρ i ∧
      plane (d i) (u i) = parameterRay (labelAt (q i) m) (ρ i) ∧
      1/TransitWindow.factor (d i) M ≤ ρ i) : False := by
  let c i := plane (d i) (u i)
  have hn : ∀ᶠ i in atTop, ρ i ≤ 1/TransitWindow.factor (d i) 1 := by
    filter_upwards [hg.eventually (gt_mem_nhds one_pos)] with i hi
    exact (le_div_iff₀' (pos_factor _ _)).mpr hi.le
  obtain ⟨n,h⟩ := eventually_atTop.mp (hs.and hn)
  let a i := n+i
  have he (i : ℕ) := h (a i) (Nat.le_add_right _ _)
  choose P hc hb hx ht hp using fun i => reach (he i).1.1 (he i).1.2.1 (he i).1.2.2 (he i).2
  obtain ⟨l,S,hl,_,hS⟩ := PathLimits.select (P := P)
    (isCompact_closedBall _ _) hc hb
  let b := a ∘ l
  have hb' : Tendsto b atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_left _ _) hl
  have hw : (1/4:ℂ) ∈ S := by
    apply sample_mem hS.outer tendsto_id (t := fun _ => 0)
    simp only [comp_apply,id_eq,hx]
    exact (to_cusp hd hu).comp hb'
  have hr : ready t 1 (1/4) := by
    intro k hk
    have h₀ := RightAccess.inside 0
    rw [interior_basin] at h₀
    simpa [show k = 0 by omega] using h₀
  have h₁ : Tendsto (fun i => TransitWindow.height (d i) (u i) 1 (c i)) atTop (𝓝 0) := by
    refine hg.congr' ?_
    filter_upwards [hs] with i hi
    have hh := parameter_ray_height (show ‖labelAt (q i) m‖ = 1 from direction_norm _) hi.1
    rw [← hi.2.1] at hh
    unfold TransitWindow.height
    rw [← hh]
    rfl
  have h₂ := tendsto_nhds_unique (height_limit hd hu (to_cusp hd hu) hr) h₁
  have h₃ : Tendsto (fun i => TransitWindow.height (d i) (u i) 1 0) atTop (𝓝 0) := by
    have hh := hg.div_const 2
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hs] with i hi
    have hy := parameter_ray_height (show ‖labelAt (q i) m‖ = 1 from direction_norm _) hi.1
    rw [← hi.2.1,(critical_height _).1] at hy
    rw [← hy,TransitWindow.height]
    ring
  exact no_limit (hd.comp hb') (hu.comp hb') (hq.comp hb') (reindex ha hb')
    (Eventually.of_forall fun i s => (hp (l i) s).2.2) hS
    (Eventually.of_forall fun i => hc (l i))
    (geometric (hd.comp hb') one_pos (Eventually.of_forall fun i s =>
      ⟨(hp (l i) s).1,(hp (l i) s).2.1⟩))
    (h₃.comp hb') hw hr h₂ (by norm_num) (Eventually.of_forall fun i => ht (l i))

end LeanLibrary.PrimaryExitLimit
