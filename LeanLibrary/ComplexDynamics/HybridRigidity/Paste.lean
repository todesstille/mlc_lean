module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Germ
public import TauCeti.Analysis.Complex.Liouville

/-! Topological and analytic conclusions of the external replacement, in every degree. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open Bornology Asymptotics
variable {P Q : ℂ[X]} {H G : ℂ → ℂ} {V : Set ℂ} {d : ℕ} {a b u : ℂ}

structure Replacement (P Q : ℂ[X]) (H G : ℂ → ℂ) : Prop where
  continuous : Continuous G
  eq : EqOn G H P.filledJuliaSet
  external : AnalyticOnNhd ℂ G P.filledJuliaSetᶜ
  inj : InjOn G P.filledJuliaSetᶜ
  slope : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => G z / z) (cobounded ℂ) (𝓝 c)
  conjugates : ∀ z, G (P.eval z) = Q.eval (G z)

variable (E : Exterior P.filledJuliaSet) (F : Exterior Q.filledJuliaSet)

def transfer (u : ℂ) (x : ℂ) : ℂ := F.point (u * E.coord x)

theorem transfer_growth (hu : ‖u‖ = 1) (hg : EqOn G (transfer E F u) P.filledJuliaSetᶜ) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => G z / z) (cobounded ℂ) (𝓝 c) := by
  have hn := mul_ne_zero (show u ≠ 0 from norm_ne_zero_iff.mp (by rw [hu];norm_num)) E.residue
  have hc := (tendsto_nhds_of_tendsto_nhdsWithin E.coord_zero).const_mul u
  rw [mul_zero] at hc
  have h := ((F.pole 0 (mem_ball_self one_pos)).continuousAt.tendsto.comp hc).div
    (E.asymptotic.const_mul u) hn
  refine ⟨_,div_ne_zero F.residue hn,h.congr' ?_⟩
  filter_upwards [E.far] with x hx
  have hz := rotate_disk hu (E.back hx).1
  simp only [comp_apply,Pi.div_apply,F.identity hz,hg hx,transfer,← mul_assoc]
  exact mul_div_mul_left _ _ (disk_ne hz)

theorem transfer_lands (g : Germ P Q V H) {A : ℂ → ℂ} {S : Set ℂ} {T : ℝ}
    (hu : ‖u‖ = 1) (ht : 0 < T) (hi : MapsTo E.point (collar T) V)
    (hs : IsCompact S) (hr : S ⊆ rightPlane)
    (hid : ∀ z ∈ collar (T/2), relativeShift A z ∈ S ∧
      rescaledArg (u*z) (relativeShift A z) = transport E F H z)
    (x : ℂ) (hx : x ∈ P.filledJuliaSet) :
    Tendsto (transfer E F u) (𝓝[P.filledJuliaSetᶜ] x) (𝓝 (H x)) := by
  have hd := depth_limit.comp (E.edge_limit hx)
  have he : ∀ᶠ y in 𝓝[P.filledJuliaSetᶜ] x, E.coord y ∈ collar (T/2) ∧ y ∈ P.filledJuliaSetᶜ := by
    filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds (half_pos ht))]
      with y hy hh using ⟨⟨(E.back hy).1,hh⟩,hy⟩
  refine F.remove_shift (z := fun y => u * E.coord y) (w := relativeShift A ∘ E.coord)
    hs hr (he.mono fun y hy => ⟨rotate_disk hu hy.1.1,(hid _ hy.1).1⟩) ?_ ?_
  · simpa only [comp_def,depth,norm_mul,hu,one_mul] using hd
  · have hh := (g.opened.continuousOn_iff.mp g.continuous (g.contains hx)).tendsto
    refine (hh.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [he] with y hy
    have hv : y ∈ V := (E.back hy.2).2 ▸ hi
      (show E.coord y ∈ collar T from ⟨hy.1.1,hy.1.2.trans (half_lt_self ht)⟩)
    have ho : H y ∈ Q.filledJuliaSetᶜ := mt (g.marked y hv).mp hy.2
    rw [comp_apply,(hid _ hy.1).2,transport,(E.back hy.2).2,(F.back ho).2]

theorem transfer_dynamics (hu : ‖u‖ = 1) (he : a*u = b*u^d)
    (hp : ∀ z ∈ puncturedBall, E.coord (P.eval (E.point z)) = a*z^d)
    (hq : ∀ z ∈ puncturedBall, F.coord (Q.eval (F.point z)) = b*z^d)
    (x : ℂ) (hx : x ∈ P.filledJuliaSetᶜ) :
    transfer E F u (P.eval x) = Q.eval (transfer E F u x) := by
  have hz := (E.back hx).1
  have hP := hp _ hz
  rw [(E.back hx).2] at hP
  have hq' := hq _ (rotate_disk hu hz)
  have hy : Q.eval (F.point (u*E.coord x)) ∈ Q.filledJuliaSetᶜ :=
    mt (eval_mem Q _).mp (F.out (rotate_disk hu hz)).1
  suffices hh : u * E.coord (P.eval x) = F.coord (Q.eval (F.point (u * E.coord x))) by
    rw [transfer,hh,(F.back hy).2]; rfl
  rw [hP,hq',mul_pow,← mul_assoc b,← he]; ring

/-- The extension is conformal on the complement, continuous even at
irregular boundary points, and conjugates the two polynomials globally. -/
theorem replace_exterior (g : Germ P Q V H) (hd : 2 ≤ d)
    (hp : P.natDegree = d) (hq : Q.natDegree = d)
    (hP : IsConnected P.filledJuliaSet) (hQ : IsConnected Q.filledJuliaSet) :
    ∃ G, Replacement P Q H G := by
  classical
  obtain ⟨E⟩ := exterior_exists (hp.symm ▸ hd : 2 ≤ P.natDegree) hP
  obtain ⟨F⟩ := exterior_exists (hq.symm ▸ hd : 2 ≤ Q.natDegree) hQ
  obtain ⟨a,ha,pa⟩ := E.power hd hp
  obtain ⟨b,hb,pb⟩ := F.power hd hq
  obtain ⟨T,ht,hi⟩ := E.collar_in g.opened g.contains
  obtain ⟨hj,L,hc,hl⟩ := transport_log E F g hi
  obtain ⟨u,A,hu,he,hc',hl',hs⟩ := align ha hb hd ht hc hl (transport_power E F g hi hd pa pb)
  obtain ⟨S,hS,hr,hi'⟩ := shift_compact ha hu hd ht hj hc' hl' hs
  let G := P.filledJuliaSet.piecewise H (transfer E F u)
  have inK : EqOn G H P.filledJuliaSet := piecewise_eqOn _ _ _
  have extK : EqOn G (transfer E F u) P.filledJuliaSetᶜ := piecewise_eqOn_compl _ _ _
  have ho := E.compact.isClosed.isOpen_compl
  have han : AnalyticOnNhd ℂ G P.filledJuliaSetᶜ := by
    intro x hx
    have hu' : AnalyticAt ℂ (fun y => u * E.coord y) x :=
      (analyticAt_const (v := u)).fun_mul (E.coordA _ hx)
    have h : AnalyticAt ℂ (transfer E F u) x :=
      (F.pointA _ (rotate_disk hu (E.back hx).1)).comp_of_eq hu' rfl
    exact h.congr (Filter.mem_of_superset (ho.mem_nhds hx)
      fun _ hy => (extK hy).symm)
  refine ⟨G,?_,inK,han,?_,transfer_growth E F hu extK,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ P.filledJuliaSet
    · have h₁ := (g.continuous.mono g.contains x hx).congr inK (inK hx)
      have h₂ : ContinuousWithinAt G P.filledJuliaSetᶜ x := by
        rw [ContinuousWithinAt,inK hx]
        exact (transfer_lands E F g hu ht hi hS hr hi' x hx).congr'
          (Filter.mem_of_superset self_mem_nhdsWithin fun _ hy => (extK hy).symm)
      simpa only [union_compl_self,continuousWithinAt_univ] using h₁.union h₂
    · exact (han x hx).continuousAt
  · intro x hx y hy hxy
    rw [extK hx,extK hy] at hxy
    have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    exact E.coordInj hx hy (mul_left_cancel₀ hn (F.inj (rotate_disk hu (E.back hx).1)
      (rotate_disk hu (E.back hy).1) hxy))
  · intro z
    by_cases hz : z ∈ P.filledJuliaSet
    · rw [inK ((eval_mem P z).mpr hz),inK hz,g.intertwines z (g.contains hz)]
    · rw [extK (show P.eval z ∈ P.filledJuliaSetᶜ from mt (eval_mem P z).mp hz),extK hz]
      exact transfer_dynamics E F hu he pa pb z hz

end LeanLibrary.HybridRigidity
