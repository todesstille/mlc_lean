module

public import LeanLibrary.ComplexDynamics.EscapePaths.RightLimit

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

def throughTip (G Z : ℂ → ℂ) (b : ℤ) (z : ℂ) := G (-start Z (z+b))

theorem through_tip (h : Parametrization Qzero Z) (hg : AnalyticAt ℂ G tip)
    (ht : ∀ᶠ z in 𝓝 tip, trace (G z) = z) (b : ℤ) :
    ∃ r : ℝ, far r ⊆ rightSide b ∧ AnalyticOnNhd ℂ (throughTip G Z b) (far r) ∧
      ∀ z ∈ far r, trace (throughTip G Z b z) = -start Z (z+b) := by
  obtain ⟨r,hr⟩ := east_bound ((east_gt (1-b)).and
    ((start_east h b).eventually (hg.eventually_analyticAt.and ht)))
  exact ⟨r,fun _ hz => (hr _ hz).1,fun z hz => (hr z hz).2.1.comp
    (f := fun z : ℂ => -start Z (z+b)) (start_hol h (show z ∈ rightSide b from (hr z hz).1)).neg,
    fun z hz => (hr z hz).2.2⟩

theorem DownLift.tip_match (h : DownLift Y E)
    (hs : ∀ z ∈ down, trace (E (z+1)) = -Q (trace (E z))) :
    ∃ (b : ℤ) (G : ℂ → ℂ), trace (G tip) = tip ∧ deriv trace (G tip) ≠ 0 ∧
      AnalyticAt ℂ G tip ∧ (∀ᶠ z in 𝓝 tip, trace (G z) = z) ∧
      ∀ {Z}, Parametrization Qzero Z →
        ∃ r : ℝ, far r ⊆ rightSide b ∧ AnalyticOnNhd ℂ (throughTip G Z b) (far r) ∧
          (∀ z ∈ far r, trace (throughTip G Z b z) = -start Z (z+b)) ∧
          EqOn (throughTip G Z b) E (far r ∩ down) := by
  obtain ⟨b,hb⟩ := signed_match h hs
  have hx : StripLimit (trace ∘ E) tip :=
    fun H _ he => signed_limit (continuous_trace.comp_continuousOn h.hol.continuousOn)
      (fun z hz => h.inside hz) hs H he
  obtain ⟨a,G,ht,hd,hg,ha,hr,hj⟩ := hx.tip_chart h.hol
  subst a
  refine ⟨b,G,ht,hd,hg,hr,?_⟩
  intro Z hZ
  obtain ⟨r,hs',hh,he⟩ := through_tip hZ hg hr b
  refine ⟨r,hs',hh,he,?_⟩
  obtain ⟨A,hA⟩ := hj 2
  let z : ℂ := ↑(max r A + 1) - I
  have hz : z ∈ strip A 2 ∩ far r := by
    simp only [strip,far,z,mem_inter_iff,mem_ofPred,sub_re,ofReal_re,I_re,sub_zero,
      sub_im,ofReal_im,I_im]
    exact ⟨⟨by linarith [le_max_right r A],by norm_num,by norm_num⟩,by linarith [le_max_left r A]⟩
  have hl : throughTip G Z b =ᶠ[𝓝 z] E := by
    filter_upwards [((strip_open A 2).inter (far_open r)).mem_nhds hz] with w hw
    unfold throughTip
    rw [← hb hZ w (strip_down _ _ hw.1) (hs' hw.2),hA w hw.1]
  exact (hh.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (h.hol.mono inter_subset_right) ((far_convex r).inter down_convex).isPreconnected
      ⟨hz.2,strip_down _ _ hz.1⟩ hl

end LeanLibrary.EscapePaths
