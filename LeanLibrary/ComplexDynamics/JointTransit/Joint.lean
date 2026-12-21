module

public import LeanLibrary.ComplexDynamics.CuspInterior.Result

/-! Joint convergence on the cusp basin at arbitrary depths. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JointTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

section Topology

variable {E F : Type*} [MetricSpace E] [TopologicalSpace F]
variable {p : E} {q : F} {f : ℕ → E → F} {d' : ℕ → ℕ} {u' : ℕ → E}

theorem extend_limit (hd : StrictMono d') (hu : Tendsto u' atTop (𝓝 p)) :
    Tendsto (Function.extend d' u' (fun _ => p)) atTop (𝓝 p) := by
  intro V hV
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu hV)
  rw [mem_map]
  filter_upwards [eventually_ge_atTop (d' N)] with m hm
  change Function.extend d' u' (fun _ => p) m ∈ V
  by_cases he : ∃ n, d' n = m
  · obtain ⟨n,rfl⟩ := he
    rw [hd.injective.extend_apply]
    exact hN n (hd.le_iff_le.mp hm)
  rw [Function.extend_apply' _ _ _ he]
  exact mem_of_mem_nhds hV

theorem joint (hh : ∀ u : ℕ → E, Tendsto u atTop (𝓝 p) →
    Tendsto (fun n => f n (u n)) atTop (𝓝 q)) :
    Tendsto (fun x : ℕ × E => f x.1 x.2) (atTop ×ˢ 𝓝 p) (𝓝 q) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro a ha V hV
  have hd := tendsto_fst.comp ha
  have hu := tendsto_snd.comp ha
  by_contra hn
  obtain ⟨r,hr,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨g,hg,h₁⟩ := strictMono_subseq_of_tendsto_atTop (hd.comp hr.tendsto_atTop)
  have he := extend_limit h₁ ((hu.comp hr.tendsto_atTop).comp hg.tendsto_atTop)
  obtain ⟨n,h₂⟩ := ((hh _ he).comp h₁.tendsto_atTop |>.eventually
    (show ∀ᶠ z in 𝓝 q, z ∈ V from hV)).exists
  rw [comp_apply,h₁.injective.extend_apply] at h₂
  exact hf (g n) h₂

end Topology

end LeanLibrary.JointTransit
