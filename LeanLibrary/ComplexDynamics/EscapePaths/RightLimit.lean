module

public import LeanLibrary.ComplexDynamics.EscapePaths.QuadraticMatch

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.NearParabolicFamily LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

local notation "east" => Filter.comap Complex.re atTop
variable {G : ℂ → ℂ}

def far (r : ℝ) := {z : ℂ | r < z.re}

theorem far_open (r : ℝ) : IsOpen (far r) := isOpen_lt continuous_const continuous_re
theorem far_convex (r : ℝ) : Convex ℝ (far r) := convex_halfSpace_gt Complex.reLm.isLinear _

theorem east_bound {P : ℂ → Prop} (h : ∀ᶠ z in east, P z) :
    ∃ r : ℝ, ∀ z ∈ far r, P z := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨r,fun z hz => hr _ (le_of_lt hz) z rfl⟩

theorem east_gt (r : ℝ) : ∀ᶠ z : ℂ in east, r < z.re :=
  (tendsto_comap.eventually (eventually_gt_atTop r))

/-- The convergence to the second preimage of the parabolic fixed
point is uniform in the whole imaginary coordinate. -/
theorem start_east (h : Parametrization Qzero Z) (b : ℤ) :
    Tendsto (fun z : ℂ => -start Z (z+b)) east (𝓝 tip) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [east_gt (1-b),east_gt (5/ε - b)] with z hz ht
  have H := (h.ends _ (right_mem (show z ∈ rightSide b from hz))).2
  have hh : 5/ε < 1+‖z+b‖ := by
    have := re_le_norm (z+b)
    rw [add_re,intCast_re] at this
    linarith
  have h1 := (div_lt_iff₀ he).mp hh
  have h2 : (27/16:ℝ)*‖Z (z+b)‖ < ε := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1 + ‖z+b‖)
    linarith
  rw [dist_neg_neg,dist_eq_norm,start,affine_zero,add_sub_cancel_right,norm_mul,
    show ‖(27/16:ℂ)‖ = 27/16 by norm_num]
  exact h2

theorem signed_match (h : DownLift Y E)
    (hs : ∀ z ∈ down, trace (E (z+1)) = -Q (trace (E z))) :
    ∃ b : ℤ, ∀ {Z}, Parametrization Qzero Z →
      ∀ z ∈ down, z ∈ rightSide b → trace (E z) = -start Z (z+b) := by
  obtain ⟨b,hb⟩ := h.clock
  have hg : AnalyticOnNhd ℂ (fun z => -trace (E z)) down :=
    (first_entire.comp h.hol (fun _ _ => mem_univ _)).neg
  have hh (z : ℂ) (hz : z ∈ down) : -trace (E (z+1)) = Q (-trace (E z)) := by
    rw [hs _ hz,neg_neg]; simp [quadraticMap]
  exact ⟨b,fun hZ z hz ht => neg_eq_iff_eq_neg.mp (match_start hg hb hh hZ z hz ht)⟩

end LeanLibrary.EscapePaths
