module

public import LeanLibrary.ComplexDynamics.Tuning.RootFold

/-! The parent multiplier as a companion at satellite roots. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.BoundaryExtension LeanLibrary.CardioidPortrait
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.ReturnFilledSet LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnLocus LeanLibrary.CanonicalRays

variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Bornology LeanLibrary.FixedPairUniqueness

variable {B : ℝ}

/-- In a satellite collision use the old cycle, with multiplier taken
for the whole return. Its slope in the new multiplier is exactly -1/q. -/
theorem satellite_companion {q : ℕ} (hb : Branch (n*q) w z 1 g)
    (hn : 0 < n) (hq : 1 < q) (hp : minimalPeriod (quadraticMap w) z = n)
    (hr : IsPrimitiveRoot (value n (w,z)) q) :
    ∃ p, Companion (n*q) g p (q:ℝ)⁻¹ := by
  obtain ⟨x,μ,_,b,hx,_,hb',hμ,hder,hcycle⟩ := satellite_coordinates hn hq hp hr
  obtain ⟨ha,h0,_,hright,ht⟩ := inverse_at_one hb' hμ
  have hc := quadratic_collision hn hq hp hr
  let L := LeanLibrary.Satellite.old (family w n) x q
  have hL : AnalyticAt ℂ L 0 := LeanLibrary.Satellite.analytic_old hc.analytic hx q
  have hL0 : L 0 = 1 := hc.old_zero hx
  have hid : μ ∘ b =ᶠ[𝓝 1] id := hright
  have he := (hder.comp_of_eq 1 ha.differentiableAt.hasDerivAt h0.symm).deriv
  rw [hid.deriv_eq,deriv_id] at he
  refine ⟨L ∘ b,hL.comp_of_eq ha h0,by rw [comp_apply,h0,hL0],?_,?_⟩
  · rw [(hL.differentiableAt.hasDerivAt.comp_of_eq 1 ha.differentiableAt.hasDerivAt
      h0.symm).deriv,ofReal_inv,ofReal_natCast]
    have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hq'
    rw [mul_neg,mul_inv_cancel₀ hq']
    change 1 = -(q:ℂ) * deriv L 0 * deriv b 1 at he
    linear_combination he
  · have hh := hb.captures
    rw [nhds_prod_eq] at hh
    obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hh
    have hu : Tendsto (fun s : ℂ => w+s) (𝓝[≠] 0) (𝓝 w) := by
      simpa only [add_zero,id_eq] using ((show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).const_add w)
    filter_upwards [ht.eventually (hcycle V hV),ht.eventually (hu.eventually hU),
      ht.eventually (mem_nhdsWithin_of_mem_nhds hx.fixed),ht.eventually self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hright] with t hcy hU' hfix ht' ht'' hno
    obtain ⟨y,hy,hper,hval⟩ := hcy
    have hg : g t = w+b t := by
      have hh' : g (value (n*q) (w+b t,y)) = w+b t :=
        hUV (show (w+b t,y) ∈ U ×ˢ V from ⟨hU',hy⟩) (by simpa using
          (show b t ≠ 0 from ht')) hper
      rwa [show value (n*q) (w+b t,y) = μ (b t) from hval,ht''] at hh'
    rw [hg] at hno
    have hv : (quadraticMap (w+b t))^[n*q] (x (b t)) = x (b t) := by
      rw [iterate_mul]
      exact (IsFixedPt.iterate hfix q).eq
    have hh' := hno _ hv
    unfold value at hh'
    rw [iterate_mul,(HasDerivAt.iterate _ (((differentiable_quadraticMap _).iterate n)
      (x (b t))).hasDerivAt hfix q).deriv] at hh'
    exact hh'

theorem root_companion (hr : IsRoot n J w) (hg : DiskChart n J g) :
    ∃ (r : ℝ) (p : ℂ → ℂ), 0 < r ∧ Companion n g p r := by
  obtain ⟨a,q,z,ha,hq,rfl,hp,hu⟩ := hr.2.2
  have hz : (quadraticMap w)^[a] z = z := hp ▸ iterate_minimalPeriod
  have ht : UnitTime w z (a*q) := by
    refine ⟨Nat.mul_pos ha hq,by rw [iterate_mul]; exact (IsFixedPt.iterate hz q).eq,?_⟩
    unfold value
    rw [iterate_mul,(HasDerivAt.iterate _ (((differentiable_quadraticMap w).iterate a) z).hasDerivAt hz q).deriv]
    exact hu.pow_eq_one
  have ⟨hb,hs⟩ := root_branch hr hg ht
  rcases hs with ⟨_,_,hh⟩ | ⟨_,⟨d,k,hd,hk,he,hp',hu'⟩,_⟩
  · obtain ⟨p,hp'⟩ := primitive_companion hb (hh rfl).1 (hh rfl).2
    exact ⟨_,p,one_pos,hp'⟩
  · rw [he] at hb ⊢
    obtain ⟨p,hh⟩ := satellite_companion hb hd hk hp' hu'
    have h : 0 < k := by omega
    exact ⟨_,p,by positivity,hh⟩

end LeanLibrary.Tuning
