module

public import LeanLibrary.ComplexDynamics.EscapePaths.Descent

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

theorem Support.follow (h : Support F D G E b W) (s : Sheet F D)
    (hp : MarkedPath F D k f (repeatTarget b n)) :
    Link G E W k k (f 0) (f 1) := by
  obtain ⟨r,δ,_,hd⟩ := hp.safe_disks s zero_lt_one
  have hc := (h.motion.laps h.closed n).outside hp.cont hd.phase.pos
  obtain ⟨g,hg,ht⟩ := hd.select hp s h.family h.reads hc.toDeforms hc.out
  have hr := hd.phase.pos
  have hu (t : J) (he : lap n t = 0) : Realizes G W k (f t) (fun i => g i t) := by
    refine ⟨hg.tendsto_at t,?_,2*r,by positivity,?_⟩
    · filter_upwards [ht] with i hi
      simpa only [laps,he] using sub_eq_zero.mp (hi.1.root t)
    · filter_upwards [ht] with i hi z hz h'
      apply hi.1.only _ _ hz
      simpa only [residual,laps,he] using sub_eq_zero.mpr h'
  exact ⟨_,_,_,disks_compact hp.cont r,hu 0 (lap_start n),hu 1 (lap_end n),
    ht.mono fun _ hn => hn.1.connection hn.2 (Subset.refl _)⟩

theorem Support.base_laps_boundary (h : Support F D G E b W) (s : Sheet F D)
    (p : BoundaryLoop D b) (ha : turn a = target (b 0)) (n : ℕ) :
    Link G E W 0 0 a (a-n) := by
  let f (t : J) := a + b 0 - wind b n t
  have he (t : J) : turn (f t) = repeatTarget b n t := by
    have H : turn (a + b 0) = 1 := by
      have hh := ha
      unfold target turn at hh
      rw [turn,mul_add,Complex.exp_add,hh,mul_neg,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    unfold turn at H
    unfold f
    rw [sub_eq_add_neg,turn,mul_add,Complex.exp_add,H,one_mul]; rfl
  have hf : MarkedPath F D 0 f (repeatTarget b n) :=
    ⟨continuous_const.sub (wind_cont p.cont p.shift n),p.repeated n,
      fun t => ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,he t⟩⟩
  have hj := h.follow s hf
  rw [show f 0 = a by simp [f],show f 1 = a-n by unfold f; rw [wind_end]; ring] at hj
  exact hj

theorem Support.base_laps (h : Support F D G E b W) (s : Sheet F D)
    (p : Loop D b) (ha : turn a = target (b 0)) (n : ℕ) :
    Link G E W 0 0 a (a-n) :=
  h.base_laps_boundary s p.boundary ha n

theorem Support.base_join_boundary (h : Support F D G E b W) (s : Sheet F D)
    (p : BoundaryLoop D b) (ha : turn a = target (b 0)) (hw : turn w = target (b 0)) :
    Link G E W 0 0 a w := by
  obtain ⟨m,hm⟩ := phase_diff (ha.trans hw.symm)
  rcases le_total 0 m with hl|hl
  · have H := h.base_laps_boundary s p ha m.toNat
    have he : a - (m.toNat:ℂ) = w := by rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg hl]; ring
    rwa [he] at H
  · have H := (h.base_laps_boundary s p hw (-m).toNat).symm
    have he : w - ((-m).toNat:ℂ) = a := by
      rw [hm,← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr hl),Int.cast_neg]; ring
    rwa [he] at H

theorem Support.base_join (h : Support F D G E b W) (s : Sheet F D)
    (p : Loop D b) (ha : turn a = target (b 0)) (hw : turn w = target (b 0)) :
    Link G E W 0 0 a w :=
  h.base_join_boundary s p.boundary ha hw

end LeanLibrary.EscapePaths
