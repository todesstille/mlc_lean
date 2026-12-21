module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Boundary

/-! Transport of a positively oriented local conjugacy to the external annuli. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

variable {K V : Set ℂ} {P Q : ℂ[X]} {H : ℂ → ℂ} {x a b : ℂ} {d : ℕ}

/-- Positive winding about one interior or boundary point of K, expressed
by a continuous argument of the quotient off K. Only a germ is required. -/
def DirectOn (H : ℂ → ℂ) (V K : Set ℂ) : Prop :=
  ∃ x ∈ K, ∃ l : ℂ → ℂ, ContinuousOn l (V ∩ Kᶜ) ∧
    ∀ z ∈ V ∩ Kᶜ, Complex.exp (l z) = (H z - H x)/(z - x)

/-- A weak topological interface. No inverse, global extension or
smoothness of H is needed in the boundary argument. -/
structure Germ (P Q : ℂ[X]) (V : Set ℂ) (H : ℂ → ℂ) : Prop where
  opened : IsOpen V
  contains : P.filledJuliaSet ⊆ V
  continuous : ContinuousOn H V
  marked : ∀ z ∈ V, H z ∈ Q.filledJuliaSet ↔ z ∈ P.filledJuliaSet
  direct : DirectOn H V P.filledJuliaSet
  intertwines : ∀ z ∈ V, H (P.eval z) = Q.eval (H z)

theorem Exterior.logPole (E : Exterior K) (hx : x ∈ K) :
    ∃ B, ContinuousOn B unitBall ∧
      ∀ z ∈ puncturedBall, Complex.exp (B z) = (E.point z - x)*z := by
  let f (z : ℂ) := E.num z - z*x
  have he (z : ℂ) (hz : z ∈ puncturedBall) : f z = (E.point z - x)*z := by
    rw [show f z = E.num z - z*x from rfl,E.identity hz]; ring
  have hf : ContinuousOn f unitBall :=
    E.pole.continuousOn.sub (continuousOn_id.mul continuousOn_const)
  have hn : (0:ℂ) ∉ f '' unitBall := by
    rintro ⟨z,hz,h0⟩
    by_cases h : z = 0
    · simp [f,h,E.residue] at h0
    have hu : z ∈ puncturedBall := ⟨hz,h⟩
    rw [he z hu] at h0
    exact (E.out hu).1 ((sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h)).symm ▸ hx)
  obtain ⟨B,hc,hb⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    disk_simply_connected isOpen_ball hf hn
  exact ⟨B,hc,fun z hz => (hb hz.1).trans (he z hz)⟩

theorem Exterior.collar_in (E : Exterior K) (ho : IsOpen V) (hi : K ⊆ V) :
    ∃ T : ℝ, 0 < T ∧ MapsTo E.point (collar T) V := by
  obtain ⟨r,hr,ht,hm⟩ := E.band ho hi
  refine ⟨-Real.log r,neg_pos.mpr (Real.log_neg hr ht),fun z hz => hm ⟨?_,disk_lt hz.1⟩⟩
  have h := hz.2
  rw [depth,neg_lt_neg_iff] at h
  exact lt_of_not_ge (fun he => h.not_ge (Real.log_le_log
    (norm_pos_iff.mpr (disk_ne hz.1)) he))

theorem Exterior.edge_limit (E : Exterior K) (hx : x ∈ K) :
    Tendsto E.coord (𝓝[Kᶜ] x) rim := by
  refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩,?_⟩)
  · obtain ⟨U,ho,hi,hl⟩ := E.edge hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds (hi hx))] with z hz h using hl _ h hz
  · filter_upwards [self_mem_nhdsWithin] with z hz using (disk_lt (E.back hz).1).trans hr
  · filter_upwards [self_mem_nhdsWithin] with z hz using disk_lt (E.back hz).1

theorem depth_limit : Tendsto depth rim (𝓝 0) := by
  unfold depth
  simpa only [comp_def,Real.log_one,neg_zero,Pi.neg_def] using
    ((Real.continuousAt_log one_ne_zero).tendsto.comp rim_norm).neg

variable (E : Exterior P.filledJuliaSet) (F : Exterior Q.filledJuliaSet)

def transport (H : ℂ → ℂ) (z : ℂ) := F.coord (H (E.point z))

theorem transport_log (g : Germ P Q V H) {T : ℝ} (hi : MapsTo E.point (collar T) V) :
    MapsTo (transport E F H) (collar T) puncturedBall ∧
    ∃ L, ContinuousOn L (collar T) ∧ ∀ z ∈ collar T, Complex.exp (L z) = transport E F H z / z := by
  let j := transport E F H
  have h (z : ℂ) (hz : z ∈ collar T) : H (E.point z) ∈ Q.filledJuliaSetᶜ :=
    mt (g.marked _ (hi hz)).mp (E.out hz.1).1
  have hm : MapsTo j (collar T) puncturedBall := fun z hz => (F.back (h z hz)).1
  have hc : ContinuousOn E.point (collar T) := E.pointA.continuousOn.mono (fun _ hz => hz.1)
  have hj : ContinuousOn j (collar T) := F.coordA.continuousOn.comp
    (g.continuous.comp hc hi) (fun z hz => h z hz)
  obtain ⟨x,hx,l,hl,he⟩ := g.direct
  obtain ⟨B,hb,eb⟩ := E.logPole hx
  obtain ⟨C,hc',ec⟩ := F.logPole ((g.marked _ (g.contains hx)).mpr hx)
  refine ⟨hm,fun z => C (j z) - B z - l (E.point z),
    ((hc'.comp hj (fun z hz => (hm hz).1)).sub (hb.mono (fun _ hz => hz.1.1))).sub
      (hl.comp hc (fun z hz => ⟨hi hz,(E.out hz.1).1⟩)),?_⟩
  intro z hz
  have hx0 : E.point z - x ≠ 0 := sub_ne_zero.mpr fun e => (E.out hz.1).1 (e.symm ▸ hx)
  have hy0 : H (E.point z) - H x ≠ 0 := sub_ne_zero.mpr fun e =>
    h z hz (e.symm ▸ (g.marked _ (g.contains hx)).mpr hx)
  have hp : F.point (j z) = H (E.point z) := (F.back (h z hz)).2
  have h0 := disk_ne hz.1
  rw [Complex.exp_sub,Complex.exp_sub,ec _ (hm hz),eb _ hz.1,
    he _ ⟨hi hz,(E.out hz.1).1⟩,hp]
  change _ = j z / z
  field_simp

theorem transport_power (g : Germ P Q V H) {T : ℝ} (hi : MapsTo E.point (collar T) V)
    (hd : 2 ≤ d)
    (hp : ∀ z ∈ puncturedBall, E.coord (P.eval (E.point z)) = a*z^d)
    (hq : ∀ z ∈ puncturedBall, F.coord (Q.eval (F.point z)) = b*z^d)
    (z : ℂ) (hz : z ∈ collar (T/d)) :
    transport E F H (a*z^d) = b * (transport E F H z)^d := by
  have hv := hi (smaller hd hz)
  have hu := (E.out hz.1).1
  have hx : P.eval (E.point z) ∈ P.filledJuliaSetᶜ := mt (eval_mem P _).mp hu
  have hy : H (E.point z) ∈ Q.filledJuliaSetᶜ := mt (g.marked _ hv).mp hu
  unfold transport
  rw [← hp z hz.1,(E.back hx).2,g.intertwines _ hv,← hq _ (F.back hy).1,(F.back hy).2]

end LeanLibrary.HybridRigidity
