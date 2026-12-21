module

public import LeanLibrary.ComplexDynamics.PetalReading.Run

/-! PetalReading — Persist. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

/-- Persistence of a solution with the target moving independently of
the maps. Injectivity is only required of the limiting map. -/
theorem inverse_near {A : Set ℂ} (h : Moves U f z) (hi : InjOn f A)
    (ha : A ∈ 𝓝 z) {B : Set ℂ} (hb : B ∈ 𝓝 z) :
    ∀ᶠ q in along (f z), ∃ x ∈ B, U q.1 x = q.2 := by
  obtain ⟨S,ho,hz,_,he,hu⟩ := h.domain
  obtain ⟨r,hr,hc⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hz) (inter_mem ha hb))
  let D := ball z r
  have hd : D ⊆ S := hc.trans inter_subset_left
  have hl : TendstoLocallyUniformlyOn (fun q : ℕ × ℂ => U q.1) f (along (f z)) D := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
    obtain ⟨V,hV,hv⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp (hu.mono hd) ε hε x hx
    exact ⟨V,hV,index_limit.eventually hv⟩
  have hk : TendstoLocallyUniformlyOn (fun q : ℕ × ℂ => fun _ : ℂ => q.2)
      (fun _ => f z) (along (f z)) D := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x _ => ⟨univ,univ_mem,?_⟩
    filter_upwards [point_limit.eventually (ball_mem_nhds (f z) hε)] with q hq y _
    exact (dist_comm _ _).trans_lt (mem_ball.mp hq)
  by_contra ht
  have hg := TauCeti.hurwitz isOpen_ball isPreconnected_ball
    ((index_limit.eventually he).mono fun q hq =>
      ((hq.mono hd).differentiableOn.sub (differentiableOn_const (c := q.2))))
    (hl.sub hk)
  have hn : ∃ᶠ q in along (f z), ∀ x ∈ D, U q.1 x - q.2 ≠ 0 :=
    (not_eventually.mp ht).mono fun q hq x hx =>
      sub_ne_zero.mpr (fun he => hq ⟨x,(hc hx).2.2,he⟩)
  have hx := mem_ball_self (x := z) hr
  rcases hg hn with ha' | hb'
  · exact ha' z hx (sub_self _)
  have hx'' : ∀ᶠ x in 𝓝[≠] z, x ∈ D ∧ x ≠ z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin
  obtain ⟨x,hx',hne⟩ := hx''.exists
  exact hne (hi (hc hx').2.1 (hc hx).2.1 (sub_eq_zero.mp (hb' x hx')))

end LeanLibrary.PetalReading
