module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Access
public import TauCeti.Analysis.Complex.Runge.Approximation

/-! Exterior coordinates for arbitrary polynomials of degree at least two.
The origin in the dynamical plane need not belong to the filled Julia set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

variable {P : ℂ[X]} {K : Set ℂ}

/-- If the filled set were a singleton, both P-X and P-a would have
the same list of roots, with multiplicity. -/
theorem filled_other (hd : 2 ≤ P.natDegree) (a : ℂ) (ha : a ∈ P.filledJuliaSet) :
    ∃ b ∈ P.filledJuliaSet, b ≠ a := by
  by_contra! h
  have aux (q : ℂ[X]) (hq : q.natDegree < P.natDegree)
      (hm : ∀ z, P.eval z = q.eval z → z ∈ P.filledJuliaSet) :
      P - q = C P.leadingCoeff * ((Multiset.replicate P.natDegree a).map
        (fun z => X - C z)).prod := by
    have hs := IsAlgClosed.splits (P - q)
    have de := natDegree_sub_eq_left_of_natDegree_lt hq
    have he : (P - q).roots = Multiset.replicate P.natDegree a := by
      refine Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm.trans de, ?_⟩
      intro b hb
      have hh := isRoot_of_mem_roots hb
      exact h b (hm _ (sub_eq_zero.mp (by simpa [IsRoot.def] using hh)))
    rw [hs.eq_prod_roots,he,leadingCoeff_sub_of_degree_lt (degree_lt_degree hq)]
  have he := aux X (by simp; omega) (by
    intro z hz
    have hf : IsFixedPt P.eval z := by simpa [IsFixedPt] using hz
    refine mem_filledJuliaSet_iff.mpr ((Bornology.isBounded_singleton (x := z)).subset ?_)
    rintro _ ⟨n,rfl⟩
    exact mem_singleton_iff.mpr (hf.iterate n))
  have hg := aux (C a) (by simp; omega) (by
    intro z hz
    rw [← preimage_filledJuliaSet P,mem_preimage,hz,eval_C]
    exact ha)
  have heq : (X : ℂ[X]) = C a := sub_right_inj.mp (he.trans hg.symm)
  simpa using congrArg natDegree heq

/-- A simple pole at the centre, with a choice of basepoint anywhere in K. -/
structure Exterior (K : Set ℂ) where
  compact : IsCompact K
  point : ℂ → ℂ
  coord : ℂ → ℂ
  num : ℂ → ℂ
  pointA : AnalyticOnNhd ℂ point puncturedBall
  coordA : AnalyticOnNhd ℂ coord Kᶜ
  out : ∀ {z}, z ∈ puncturedBall → point z ∈ Kᶜ ∧ coord (point z) = z
  back : ∀ {x}, x ∈ Kᶜ → coord x ∈ puncturedBall ∧ point (coord x) = x
  pole : AnalyticOnNhd ℂ num unitBall
  residue : num 0 ≠ 0
  identity : ∀ {z}, z ∈ puncturedBall → num z = z * point z
  band : ∀ {U : Set ℂ}, IsOpen U → K ⊆ U →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ MapsTo point (outerBand r) U

open LeanLibrary.SatelliteSimplicity in
/-- An exterior chart needs only a nontrivial full continuum. -/
theorem exterior_of_full {K : Set ℂ} (hk : IsCompact K) (hc : IsConnected K)
    (hout : IsConnected Kᶜ) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hne : b ≠ a) :
    Nonempty (Exterior K) := by
  let t (x : ℂ) := x - a
  let L := t '' K
  have ht : Continuous t := continuous_id.sub continuous_const
  have mem (x : ℂ) : x ∈ L ↔ x + a ∈ K := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [t]
    · intro hy
      exact ⟨_,hy,add_sub_cancel_right x a⟩
  have mm (x : ℂ) : t x ∈ L ↔ x ∈ K := by simp [mem,t]
  have hl : Lᶜ = t '' Kᶜ := by
    ext x
    constructor
    · intro hx
      exact ⟨x+a,mt (mem x).mpr hx,add_sub_cancel_right x a⟩
    · rintro ⟨y,hy,rfl⟩
      exact mt (mm y).mp hy
  have hL : FullContinuum L :=
    ⟨hk.image ht,hc.image t ht.continuousOn,hl.symm ▸ hout.image t ht.continuousOn,
      (mem 0).mpr (by simpa),t b,(mm b).mpr hb,sub_ne_zero.mpr hne⟩
  obtain ⟨f,h⟩ := outer_map_exists hL
  let s := scale L f
  have hs : s ≠ 0 := scale_ne h
  refine ⟨⟨hk,fun z => outerPoint L f z + a,fun x => outerCoord f (t x),
    fun z => chart L f z / s + z*a,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun z hz => (point_analytic h z hz).add analyticAt_const
  · exact fun x hx => (coordinate_analytic h _ (mt (mm x).mp hx)).comp
      (analyticAt_id.sub analyticAt_const)
  · intro z hz
    obtain ⟨ho,he⟩ := point_spec h hz
    exact ⟨mt (mem _).mpr ho,by simpa only [t,add_sub_cancel_right]⟩
  · intro x hx
    obtain ⟨ho,he⟩ := point_inside h (mt (mm x).mp hx)
    exact ⟨ho,by rw [he]; exact sub_add_cancel _ _⟩
  · exact fun z hz => ((chart_analytic h z hz).div analyticAt_const hs).add
      (analyticAt_id.mul analyticAt_const)
  · simp [chart_zero h,hs]
  · intro z hz
    rw [chart_out h hz]
    change z * (s * _) / s + _ = _
    field_simp
  · intro U hu hi
    obtain ⟨r,hr,ht',he⟩ := outer_band_exists h (hu.preimage (continuous_id.add
      (continuous_const (y := a)))) (fun x hx => hi ((mem x).mp hx))
    exact ⟨r,hr,ht',he⟩

open LeanLibrary.SatelliteSimplicity in
theorem exterior_exists (hd : 2 ≤ P.natDegree) (hc : IsConnected P.filledJuliaSet) :
    Nonempty (Exterior P.filledJuliaSet) := by
  obtain ⟨a,ha⟩ := hc.nonempty
  obtain ⟨b,hb,hne⟩ := filled_other hd a ha
  have hk := isCompact_filledJuliaSet hd
  have hout : IsConnected P.filledJuliaSetᶜ :=
    hk.isConnected_compl_iff_isPolynomiallyConvex.mpr <|
      (hk.isBounded.holomorphicHull_univ_eq_self_iff_isPolynomiallyConvex (ι := Fin 1)).mp <|
      (hk.isBounded.holomorphicHull_univ_eq_self_iff_isPolynomiallyConvex (ι := Unit)).mpr
      (Complex.isPolynomiallyConvex_iff_tauCeti.mp (isPolynomiallyConvex_filledJuliaSet hd))
  exact exterior_of_full hk hc hout ha hb hne

end LeanLibrary.HybridRigidity
