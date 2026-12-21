module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Thick

/-! PeriodicWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicWindow

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

theorem compact (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (hr : ready t (k+1) 0) (hv : (lavaurs t)^[k+1] 0 ∈ K)
    (ho : IsOpen D) (hne : Dᶜ.Nonempty) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (hi : contains t k p a b D) :
    ∃ V, IsCompact V ∧ V ⊆ D ∧
      ∀ᶠ v in (atTop : Filter ℕ) ×ˢ 𝓝 t, segment k p a b V v.1 v.2 := by
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  let R (i : ℕ) : ℝ := 1/(i+1:ℝ)
  let V (i : ℕ) := K ∩ {z | R i ≤ infDist z Dᶜ}
  have hh : ∀ᶠ q in (atTop : Filter ℕ) ×ˢ L, segment k p a b (V q.1) q.2.1 q.2.2 := by
    by_contra hn
    obtain ⟨v,hv',hn'⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
    let d (n : ℕ) := (v n).2.1
    let u (n : ℕ) := (v n).2.2
    have hh : Tendsto (fun n => height (d n) (u n) (k+1) 0) atTop (𝓝 0) := by
      have hh := height_limit hv'.snd.fst hv'.snd.snd (tendsto_const_nhds (x := (0:ℂ))) hr
      rw [show value t (k+1) 0 = 0 from potential_zero.mpr hv] at hh
      exact hh
    obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract (θ := label d p)
      hv'.snd.fst hv'.snd.snd (fun _ => direction_norm _) hh
    obtain ⟨m,F,hm,hF⟩ := BottcherWindow.extract hG.times hG.phases hG.unit (precursor hG)
    have he := subprofile hG hm.tendsto_atTop
    obtain ⟨r,hp',h₁,h₂⟩ := thick ht hp hk hF he ho hne ha hb hi
    have hu := physical ht hp hk hF he
      (isOpen_lt continuous_const (continuous_infDist_pt Dᶜ)) ha ha' hb h₁ h₂
    have hlm := hl.tendsto_atTop.comp hm.tendsto_atTop
    have hi' := (uniform ht hp hk hr hv basin_open ha ha' hb (in_basin ht hp hk ha b))
    have hj := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (hv'.fst.comp hlm)).eventually (gt_mem_nhds hp')
    obtain ⟨i,hi₁,hi₂,h₃⟩ := (hu.and ((hv'.snd.comp hlm |>.eventually hi').and hj)).exists
    apply hn' (l (m i))
    intro s hs hs'
    obtain ⟨hc,hy⟩ := hi₂ s hs hs'
    exact ⟨hc,stays_filled hy,(le_of_lt h₃).trans (le_of_lt (hi₁ s hs hs').2)⟩
  obtain ⟨P,hP,T,hT,h⟩ := eventually_prod_iff.mp hh
  obtain ⟨i,hi'⟩ := hP.exists
  refine ⟨V i,(filled_compact _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt Dᶜ)),?_,hT.mono fun _ hv => h hi' hv⟩
  intro z hz
  by_contra hn
  have hh' : 0 < R i := by unfold R; positivity
  exact hh'.not_ge (hz.2.trans_eq (infDist_zero_of_mem (show z ∈ Dᶜ from hn)))

theorem two_scales (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (hr : ready t (k+1) 0) (hv : (lavaurs t)^[k+1] 0 ∈ K) :
    ∃ V, IsCompact V ∧ V ⊆ basin ∧ ∃ N : ℕ, ∃ δ > (0:ℝ),
      ∀ n ≥ N, ∀ u ∈ ball t δ, segment k p 1 2 V n u := by
  have hn : basinᶜ.Nonempty :=
    ⟨1/2,by rw [← interior_basin];exact CuspInterior.not_inside⟩
  obtain ⟨V,hV,hi,h⟩ := compact ht hp hk hr hv basin_open hn zero_lt_one (by norm_num)
    (by norm_num : (1:ℝ) ≤ 2) (in_basin ht hp hk zero_lt_one 2)
  obtain ⟨A,hA,B,hB,hH⟩ := eventually_prod_iff.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hA
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨V,hV,hi,N,δ,hδ,fun n hn _ hu => hH (hN n hn) (hd hu)⟩

end LeanLibrary.PeriodicWindow
