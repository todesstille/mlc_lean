module

public import LeanLibrary.ComplexDynamics.Tuning.WholeShift

/-! Surjectivity on all of M via the obstruction to taking a logarithm
on the boundary. No classification of interior components is used. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology TauCeti
open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.SatelliteNesting
open LeanLibrary.FullPlaneDomains LeanLibrary.PolynomialLikeReturn LeanLibrary.NestedPlaneHulls
open LeanLibrary.LogSeparation LeanLibrary.MandelbrotConnected
variable {K B : Set ℂ} {f : ℂ → ℂ}
variable {α β : ℝ} {w c d : ℂ} {m : ℕ}

/-- A nonvanishing continuous function on a full continuum has a
continuous logarithm. Extend it first, then take a sufficiently small
simply connected neighborhood on which the extension has no zeros. -/
theorem continuum_log (hk : IsCompact K) (hc : IsConnected K) (he : IsConnected Kᶜ)
    (hf : ContinuousOn f K) (hn : ∀ z ∈ K, f z ≠ 0) :
    ∃ l, ContinuousOn l K ∧ ∀ z ∈ K, exp (l z) = f z := by
  obtain ⟨g,hg,hg'⟩ := extend_log hk.isClosed hf
  let L (n : ℕ) := cthickening (thinLevel n) K
  obtain ⟨hp,ha,hl⟩ := thin_data
  have ha' : Antitone L := fun i j h => cthickening_mono (ha h) _
  have hk' (i) : IsCompact (L i) := hk.cthickening
  have hL : (⋂ i, L i) = K := by
    refine subset_antisymm ?_ (subset_iInter fun _ => self_subset_cthickening _)
    intro z hz
    have hh := (ENNReal.continuous_ofReal.tendsto 0).comp hl
    have hh' : infEDist z K ≤ ENNReal.ofReal 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hh
      (Eventually.of_forall fun i => mem_cthickening_iff.mp (mem_iInter.mp hz i))
    rw [ENNReal.ofReal_zero] at hh'
    exact hk.isClosed.closure_subset (mem_closure_iff_infEDist_zero.mpr (le_antisymm hh' bot_le))
  obtain ⟨n,hg₀⟩ := hull_in_neighborhood ha' hk' (by rwa [hL])
    (isOpen_ne_fun hg (continuous_const (y:=(0:ℂ)))) (by
      rw [hL]
      intro z hz
      exact (hg' hz).trans_ne (hn z hz))
  have hi : K ⊆ interior (filledHull (L n)) :=
    (self_subset_thickening (hp n) K).trans (interior_maximal
      ((thickening_subset_cthickening _ _).trans subset_filledHull) isOpen_thickening)
  obtain ⟨x,hx⟩ := hc.nonempty
  have hd := hull_domain (hk' n) (hi hx)
  have hi' := hc.isPreconnected.subset_connectedComponentIn hx hi
  obtain ⟨l,hl,hl'⟩ := exists_continuousOn_eqOn_exp_comp (full_domain_simple hd)
    hd.opened hg.continuousOn (by
      rintro ⟨z,hz,hz'⟩
      exact hg₀ (interior_subset (connectedComponentIn_subset _ _ hz)) hz')
  exact ⟨l,hl.mono hi',fun z hz => (hl' (hi' hz)).trans (hg' hz)⟩

/-- A continuous map out of a full continuum that admits a continuous
section on the frontier of its compact target cannot omit an interior
point. Neither boundary needs a Jordan parametrization. -/
theorem onto_of_frontier_section (hk : IsCompact K) (hc : IsConnected K)
    (he : IsConnected Kᶜ) (hb : IsCompact B) {F : K → B} (hf : Continuous F)
    {G : ↥(frontier B) → K} (hg : Continuous G) (hr : ∀ z, (F (G z) : ℂ) = z) :
    Surjective F := by
  classical
  intro d
  by_cases hd : (d:ℂ) ∈ interior B
  · by_contra hn
    obtain ⟨b,hb'⟩ := outside_hull hb
    have hn' (x : K) : (F x:ℂ) ≠ d := fun h => hn ⟨x,Subtype.ext h⟩
    have hnb (x : B) : (x:ℂ) ≠ b :=
      fun h => hb' (subset_filledHull (h ▸ x.property))
    let g : K → ℂ := fun z => pointRatio d b (F z)
    have hg' : Continuous g := ((continuous_subtype_val.comp hf).sub continuous_const).div
      ((continuous_subtype_val.comp hf).sub continuous_const) (fun z => sub_ne_zero.mpr (hnb _))
    let v (z : ℂ) := if hz : z ∈ K then g ⟨z,hz⟩ else 0
    have hv (z : K) : v z = g z := dite_eq_left z.property
    have hv' : ContinuousOn v K := continuousOn_iff_continuous_domRestrict.mpr
      (hg'.congr (fun z => (hv z).symm))
    obtain ⟨l,hl,hl'⟩ := continuum_log hk hc he hv' (by
      intro z hz
      rw [show v z = g ⟨z,hz⟩ from dite_eq_left hz]
      exact div_ne_zero (sub_ne_zero.mpr (hn' _)) (sub_ne_zero.mpr (hnb _)))
    let L (z : ℂ) := if hz : z ∈ frontier B then l (G ⟨z,hz⟩) else 0
    have hL : ContinuousOn L (frontier B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuousOn_iff_continuous_domRestrict.mp hl).comp hg).congr
        (fun z => (show L z = l (G z) from dite_eq_left z.property).symm)
    refine boundary_log_obstruction isOpen_interior (hb.isBounded.subset interior_subset)
      hd (b:=b) (fun h => hb' (subset_filledHull (closure_minimal interior_subset hb.isClosed h)))
      (hL.mono frontier_interior_subset) ?_
    intro z hz
    let x : ↥(frontier B) := ⟨z,frontier_interior_subset hz⟩
    rw [show L z = l (G x) from dite_eq_left x.property,hl' _ (G x).property,hv]
    exact congrArg (pointRatio d b) (hr x)
  exact ⟨G ⟨d,subset_closure d.property,hd⟩,Subtype.ext (hr _)⟩

theorem parameter_surjective (hw : WakeData α β m w) : Surjective (parameter hw) := by
  have hk := (return_locus_compact hw).1
  let G (z : ↥(frontier mandelbrotSet)) : returnLocus α β m w :=
    ⟨(frontierStraightening hw).symm z,
      hk.isClosed.frontier_subset ((frontierStraightening hw).symm z).property⟩
  apply onto_of_frontier_section (G:=G) hk (return_connected hw)
    (connected_complement (fun _ hz => ((return_locus_compact hw).2.1 hz).1) (locus_full hw))
    isCompact_mandelbrotSet (continuous_straightening hw)
    ((continuous_subtype_val.comp (frontierStraightening hw).symm.continuous).subtype_mk _)
  exact fun z => congrArg Subtype.val ((frontierStraightening hw).apply_symm_apply z)

theorem lift_parameter_all (hw : WakeData α β m w) (hd : d ∈ mandelbrotSet) :
    ∃ c, StraightensTo α β m w c d := by
  obtain ⟨x,hx⟩ := parameter_surjective hw ⟨d,hd⟩
  exact ⟨x,(parameter_iff hw x).mp (congrArg Subtype.val hx)⟩

end LeanLibrary.Tuning
