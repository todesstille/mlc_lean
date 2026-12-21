module

public import LeanLibrary.ComplexDynamics.EscapePaths.Confine

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Postcritical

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

theorem tip_regular (ha : trace a = tip) : deriv trace a ≠ 0 := by
  intro hd
  obtain ⟨n,hn,he⟩ := CanonicalRayCharts.critical_trace hd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply,quadraticMap_zero_right,ha] at he
  have hh := (real_post n).1
  rw [← he] at hh
  norm_num at hh

def ray (n : ℕ) : ℂ := n-I

theorem on_strip (a : ℝ) (h : 1 < r) : ∀ᶠ n in atTop, ray n ∈ strip a r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)] with n hn
  change a < (n:ℝ) at hn
  simp [ray,strip]
  exact ⟨hn,by linarith,by norm_num⟩

def StripLimit (f : ℂ → ℂ) (b : ℂ) : Prop :=
  ∀ H : ℝ, ∀ ε > 0, ∃ A : ℝ, ∀ z ∈ strip A H, dist (f z) b < ε

theorem StripLimit.along (h : StripLimit g a) : Tendsto (g ∘ ray) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := h 2 ε hε
  exact (on_strip A (by norm_num : (1:ℝ)<2)).mono fun _ hz => hA _ hz

theorem StripLimit.tip_cluster (h : StripLimit (trace ∘ g) tip) (hg : AnalyticOnNhd ℂ g down) :
    ∃ a : ℂ, trace a = tip ∧ MapClusterPt a atTop (g ∘ ray) := by
  obtain ⟨b,hb,hh⟩ := tip_confinement
  obtain ⟨A,hA⟩ := h 2 b hb
  obtain ⟨C,hC⟩ := hh _ ((strip_convex A 2).isPreconnected.image g
    (hg.continuousOn.mono (strip_down A 2))) (by rintro _ ⟨z,hz,rfl⟩; exact hA z hz)
  have hc : ∀ᶠ n in atTop, (g ∘ ray) n ∈ closedBall (0:ℂ) C :=
    (on_strip A (by norm_num : (1:ℝ)<2)).mono fun n hn =>
      mem_closedBall_zero_iff.mpr (hC _ (mem_image_of_mem g hn))
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) C).exists_mapClusterPt
    (le_principal_iff.mpr (mem_map.mpr hc))
  refine ⟨a,?_,ha⟩
  by_contra hn
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hn
  obtain ⟨n,hn,hn'⟩ := ((ha.frequently
    (continuous_trace.continuousAt.eventually (hU.eventually_mem hu))).and_eventually
    (h.along.eventually (hV.eventually_mem hv))).exists
  exact disjoint_left.mp hd hn hn'

/-- The very same inverse germ at the preimage of -1/2 serves all
bounded strips, including ones wider than the original observation strip. -/
theorem StripLimit.tip_chart (h : StripLimit (trace ∘ g) tip) (hg : AnalyticOnNhd ℂ g down) :
    ∃ (a : ℂ) (J : ℂ → ℂ), trace a = tip ∧ deriv trace a ≠ 0 ∧
      AnalyticAt ℂ J tip ∧ J tip = a ∧ (∀ᶠ z in 𝓝 tip, trace (J z) = z) ∧
      ∀ H : ℝ, ∃ A : ℝ, ∀ z ∈ strip A H, J (trace (g z)) = g z := by
  obtain ⟨a,ha,hc⟩ := h.tip_cluster hg
  have hd := tip_regular ha
  have ht := first_entire a (mem_univ _)
  let J := ht.hasStrictDerivAt.localInverse _ _ _ hd
  have hj : AnalyticAt ℂ J tip := ha ▸ ht.analyticAt_localInverse hd
  have hi : ∀ᶠ w in 𝓝 a, J (trace w) = w := ht.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨a,J,ha,hd,hj,by rw [← ha]; exact hi.self_of_nhds,?_,?_⟩
  · rw [← ha]
    exact ht.hasStrictDerivAt.eventually_right_inverse hd
  intro H
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp hj.eventually_analyticAt
  let B := max H 2
  obtain ⟨A,hA⟩ := h B r hr
  have hs := strip_down A B
  have ht' : AnalyticOnNhd ℂ (J ∘ trace ∘ g) (strip A B) := fun z hz =>
    (hh _ (hA z hz)).comp ((first_entire _ (mem_univ _)).comp (hg z (hs hz)))
  obtain ⟨n,hn,hn'⟩ := ((hc.frequently (eventually_eventually_nhds.mpr hi)).and_eventually
    (on_strip A (by unfold B; linarith [le_max_right H 2] : 1 < B))).exists
  have he := ht'.eqOn_of_preconnected_of_eventuallyEq (hg.mono hs)
    (strip_convex A B).isPreconnected hn'
    ((hg _ (hs hn')).continuousAt.eventually hn)
  refine ⟨A,fun z hz => he (show z ∈ strip A B from ⟨hz.1,?_,hz.2.2⟩)⟩
  exact lt_of_le_of_lt (neg_le_neg (le_max_left _ _)) hz.2.1

end LeanLibrary.EscapePaths
