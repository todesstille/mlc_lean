module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Reciprocal

/-! RepellingAccess — Access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

structure Access where
  a : ℂ
  ne : a ≠ 0
  f : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  small : r < 1
  zero : f 0 = 0
  hol : AnalyticOnNhd ℂ f (ball 0 r)
  left : ∀ z ∈ ball 0 r, f (full z) = z
  right : ∀ z ∈ ball 0 r, full (f z) = z
  drift : ∀ z ∈ ball 0 r, z ≠ 0 → (a / full z).re + 1/2 < (a / z).re
  reverse : ∀ z ∈ ball 0 r, z ≠ 0 → (a / z).re + 1/2 < (a / f z).re

theorem exists_access : Nonempty Access := by
  obtain ⟨a,ha,ht⟩ := reciprocal_step
  obtain ⟨f,hf,h0,hr,hl⟩ := inverse_germ
  have he : ∀ᶠ z in 𝓝 0, z ≠ 0 → (a / full z).re + 1/2 < (a / z).re := by
    have H := (continuous_re.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < (1:ℂ).re by simp; norm_num))
    filter_upwards [eventually_nhdsWithin_iff.mp H] with z hz hn
    have hw : (1:ℝ)/2 < (a/z - a/full z).re := hz hn
    rw [sub_re] at hw
    linarith
  have hh : ∀ᶠ z in 𝓝 0, z ≠ 0 → (a / z).re + 1/2 < (a / f z).re := by
    have hp : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.continuousAt.tendsto
    filter_upwards [hr,hp.eventually he] with z hq hz hn
    have hc : f z ≠ 0 := fun h => hn (by rw [← hq,h,full_zero])
    simpa only [hq] using hz hc
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hl.and (hr.and (he.and hh))))
  have hb : ∀ z ∈ ball (0:ℂ) (min s (1/2)), dist z 0 < s :=
    fun z hz => lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)
  exact ⟨⟨a,ha,f,_,lt_min hs (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    h0,fun z hz => (h (hb z hz)).1,fun z hz => (h (hb z hz)).2.1,
    fun z hz => (h (hb z hz)).2.2.1,fun z hz => (h (hb z hz)).2.2.2.1,
    fun z hz => (h (hb z hz)).2.2.2.2⟩⟩

end LeanLibrary.RepellingAccess
