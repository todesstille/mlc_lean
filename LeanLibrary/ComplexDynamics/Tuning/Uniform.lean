module

public import LeanLibrary.ComplexDynamics.Tuning.Normalization
public import LeanLibrary.ComplexDynamics.Tuning.Compactness

/-! A local uniform bound on the surgery data suffices for normality. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

/-- A normalized hybrid chart obtained from a principal solution by an
arbitrary nonsingular complex affine transformation. -/
def BoundedChart (f : ℂ → ℂ) (U : Set ℂ) (d : ℂ) (k : ℝ≥0) (R : ℝ) : Prop :=
  ∃ (L : ℂ ≃ₜ ℂ) (D : Set ℂ), Realizes f D d L ∧ (∀ z ∈ U, L (f z) = quadraticMap d (L z)) ∧
    ∃ (P : ℂ ≃ₜ ℂ) (a b : ℂ), a ≠ 0 ∧ (∀ z, L z = a * P z + b) ∧
      ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p P u v

/-- The extra constant controls the inverses before passage to the
limit. It can depend on the sequence, but not on the subsequence index. -/
def UniformNormalCharts (Y : ℂ → ℂ → ℂ) (K : Set ℂ) {E : Set ℂ}
    (χ : E → mandelbrotSet) (c : E) : Prop :=
  ∀ A : ℕ → E, Tendsto A atTop (𝓝 c) →
    ∃ (s : ℕ → ℕ) (L : ℕ → ℂ ≃ₜ ℂ) (G : ℂ ≃ₜ ℂ), StrictMono s ∧
      ChartLimit Y K (fun j => A (s j)) (fun j => χ (A (s j))) L G ∧
      ∃ (C : ℝ) (D : ℕ → Set ℂ), 1 ≤ C ∧ ∀ j,
        Realizes (Y (A (s j))) (D j) (χ (A (s j))) (L j) ∧ Bound (L j).symm C

theorem UniformNormalCharts.normal {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (h : UniformNormalCharts Y K χ c) : NormalCharts Y K χ c := by
  intro A ha
  obtain ⟨s,L,G,hs,hl,_⟩ := h A ha
  exact ⟨s,L,G,hs,hl⟩

theorem uniform_normal_of_bounded {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Straightens (Y c) K (χ c) H)
    (hu : IsOpen U) (hi : K ⊆ U) (hk : k < 1)
    (hb : ∀ᶠ (a : E) in 𝓝 c, BoundedChart (Y a) U (χ a) k R) :
    UniformNormalCharts Y K χ c := by
  intro A ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually hb)
  let t (i : ℕ) := N+i
  have ht : StrictMono t := fun i j hij => Nat.add_lt_add_left hij N
  choose L D hL he P a b hn hj hp using fun i => hN (t i) (Nat.le_add_right _ _)
  obtain ⟨s,G,hs,hg,hl,_⟩ := principal_compact hk hp
  have ha' := tendsto_subtype_rng.mp (ha.comp (ht.comp hs).tendsto_atTop)
  obtain ⟨J,hJ,hj'⟩ := normalize_limit (P:=P ∘ s) (L:=L ∘ s)
    (u₁:=a ∘ s) (u₂:=b ∘ s) (b:=fun i => χ (A (t (s i))))
    hf ha' (χ c).property hH hg hl (fun i => hn (s i)) (fun i => hj (s i))
    hu hi (.of_forall fun i => he (s i))
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  have hc : 1 ≤ (1+(k:ℝ))/(1-k) := (one_le_div (sub_pos.mpr hk')).mpr
    (by linarith [k.coe_nonneg])
  refine ⟨t ∘ s,L ∘ s,J,ht.comp hs,⟨hJ,hj',.of_forall fun i => ⟨_,hL (s i)⟩,
    U,hu,hi,.of_forall fun i => he (s i)⟩,_,D ∘ s,hc,fun i => ⟨hL _,?_⟩⟩
  let j := s i
  obtain ⟨μ,p,u,v,d,hp',hP⟩ := hp j
  obtain ⟨_,_,_,hd,_,_,_,q,_,_,hq,_,hQ⟩ := hP.reciprocal d hk hp'
  have heq : L j = (P j).trans (affine (a j) (b j) (hn j)) := Homeomorph.ext (hj j)
  change Bound (L j).symm _
  rw [heq]
  exact fun _ hh => affine_inverse
    (fun _ hw => solution_controlled hQ hd hk hq.le hw) (hn j) (b j) hh

theorem normal_of_bounded {E : Set ℂ} {χ : E → mandelbrotSet} {c : E}
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (hH : Straightens (Y c) K (χ c) H)
    (hu : IsOpen U) (hi : K ⊆ U) (hk : k < 1)
    (hb : ∀ᶠ (a : E) in 𝓝 c, BoundedChart (Y a) U (χ a) k R) :
    NormalCharts Y K χ c :=
  (uniform_normal_of_bounded hf hH hu hi hk hb).normal

theorem normal_form_slope {P : ℂ[X]} (hd : P.natDegree = 2) {a b t : ℂ} {ha : a ≠ 0}
    (h : Semiconj (affine a b ha) (fun z => P.eval z) (fun z => (quadraticPoly t).eval z)) :
    a = P.leadingCoeff := by
  have he (z : ℂ) : a * (P.coeff 0 + P.coeff 1*z + P.coeff 2*z^2) + b =
      (a*z+b)^2 + t := by
    have hh : a * P.eval z + b = (quadraticPoly t).eval (a*z+b) := h z
    rw [eval_quadraticPoly,eval_eq_sum_range,hd] at hh
    simpa [quadraticMap,Finset.sum_range_succ] using hh
  rw [← coeff_natDegree,hd]
  apply mul_left_cancel₀ ha
  linear_combination he 0 - (he 1 + he (-1))/2

/-- Normalization before imposing connectedness. The parameter is allowed
to escape and the filled set is determined by the escape domain. -/
theorem unrestricted_normalization_controlled
    (e : Escape f g U V) (hp : Piecewise g u v k) (hk : k < 1)
    (hU : ∀ z ∈ U, v z = 0) (hV : ∀ z ∈ V, v z = 0) (hr : Vᶜ ⊆ closedBall 0 R)
    (hl : Leading g 2 x) (hx : x ≠ 0) :
    ∃ (d : ℂ) (L G : ℂ ≃ₜ ℂ) (β : ℂ), Realizes f (staysIn f U) d L ∧
      Semiconj L g (quadraticMap d) ∧ (∀ z, L z = x * G z + β) ∧
      ∃ μ p a b, Data μ k R ∧ 2 ≤ p ∧ Solution μ p G a b ∧
        Invariant g u v μ ∧ ∀ z, (∀ n : ℕ, v (g^[n] z) = 0) → μ z = 0 := by
  obtain ⟨G,P,hg,hG⟩ := LeanLibrary.Surgery.straighten e hp hk hU hV hl le_rfl hx
  obtain ⟨_,μ,p,u',v',_,hμ,hinv,hz,ht,_,hs⟩ := hg.structureData
  have hb : Data μ k R := by
    refine ⟨hμ.measurable,hμ.bound,.of_forall fun z hn => hz z fun i => hV _ ?_⟩
    exact e.stable.iterate i (by_contra fun h => hn (hr h))
  obtain ⟨α,β,t,hα,he⟩ := normal_form hg.degree
  let L := G.trans (affine α β hα)
  have hL : PlaneQC L := by
    have hq := plane_of_solution hs hb hk ht.le
    obtain ⟨C,hC,hc⟩ := hq.bound
    exact ⟨⟨C,hC,fun A hA =>
      ⟨affine_qc (hc A hA).1 hα β,affine_inverse (fun S h => (hc S h).2) hα β hA⟩⟩,
      fun A x h => affine_direct (hq.direct A x h) hα β⟩
  have hm (z) (h : z ∈ U) : L (f z) = quadraticMap t (L z) := by
    rw [e.agrees h,← eval_quadraticPoly]
    exact (congrArg (affine α β hα) (hg.intertwines z)).trans (he (G z))
  have him : L '' staysIn f U = filled t := by
    change (affine α β hα ∘ G) '' _ = _
    have him : G '' staysIn f U = P.filledJuliaSet := hG.filled_image
    rw [image_comp,him,conjugate_filled he]
    rfl
  have hL' : Realizes f (staysIn f U) t L := by
    refine ⟨hL,⟨him,U,e.domain,fun z hz => hz 0,subset_univ _,mapsTo_univ _ _,?_⟩,
      fun z h => affine_direct (hG.positive z h) hα β,affine_trace hG.trace α β,
      (hL.local_bounds (filled_compact t).isBounded).2⟩
    exact fun z h => (hm z h).trans (eval_quadraticPoly _ _).symm
  have ha := (normal_form_slope hg.degree he).trans hg.leading
  refine ⟨t,L,G,β,hL',?_,fun z => by rw [← ha]; rfl,μ,p,u',v',hb,ht.le,hs,hinv,hz⟩
  intro z
  rw [← eval_quadraticPoly]
  exact (congrArg (affine α β hα) (hg.intertwines z)).trans (he (G z))

theorem unrestricted_normalization
    (e : Escape f g U V) (hp : Piecewise g u v k) (hk : k < 1)
    (hU : ∀ z ∈ U, v z = 0) (hV : ∀ z ∈ V, v z = 0) (hr : Vᶜ ⊆ closedBall 0 R)
    (hl : Leading g 2 x) (hx : x ≠ 0) :
    ∃ (d : ℂ) (L G : ℂ ≃ₜ ℂ) (β : ℂ), Realizes f (staysIn f U) d L ∧
      Semiconj L g (quadraticMap d) ∧ (∀ z, L z = x * G z + β) ∧
      ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p G u v := by
  obtain ⟨d,L,G,b,hL,he,ha,μ,p,a,b',hd,hp',hs,_⟩ :=
    unrestricted_normalization_controlled e hp hk hU hV hr hl hx
  exact ⟨d,L,G,b,hL,he,ha,μ,p,a,b',hd,hp',hs⟩

/-- Keep the common leading coefficient and the global conjugacy,
in addition to the local bounded chart. -/
theorem normalized_of_escape (hH : Realizes f K d H) (hd : d ∈ mandelbrotSet) (hi : K ⊆ U)
    (e : Escape f g U V) (hp : Piecewise g u v k) (hk : k < 1)
    (hU : ∀ z ∈ U, v z = 0) (hV : ∀ z ∈ V, v z = 0) (hr : Vᶜ ⊆ closedBall 0 R)
    (hl : Leading g 2 x) (hx : x ≠ 0) :
    K = staysIn f U ∧ ∃ (L G : ℂ ≃ₜ ℂ) (β : ℂ), Realizes f K d L ∧
      Semiconj L g (quadraticMap d) ∧ (∀ z, L z = x * G z + β) ∧
      ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p G u v := by
  obtain ⟨t,L,G,β,hL,he,ha,hs⟩ := unrestricted_normalization e hp hk hU hV hr hl hx
  have hT := germ_straightens (G:=L) hd hH.topological fun z h =>
    (e.domain.eventually_mem (hi h)).mono fun y hy => by rw [e.agrees hy,he]
  have hK : K = staysIn f U := image_injective.mpr L.injective
    (hT.filled_image.trans hL.topological.filled_image.symm)
  rw [← hK] at hL
  obtain rfl := (hH.unique ((connected_iff hH.hybrid).mpr hd) hL).1
  exact ⟨hK,L,G,β,hL,he,ha,hs⟩

theorem bounded_of_escape (hH : Realizes f K d H) (hd : d ∈ mandelbrotSet) (hi : K ⊆ U)
    (e : Escape f g U V) (hp : Piecewise g u v k) (hk : k < 1)
    (hU : ∀ z ∈ U, v z = 0) (hV : ∀ z ∈ V, v z = 0) (hr : Vᶜ ⊆ closedBall 0 R)
    (hl : Leading g 2 x) (hx : x ≠ 0) :
    BoundedChart f U d k R := by
  obtain ⟨_,L,G,β,hL,hm,hl',hs⟩ := normalized_of_escape hH hd hi e hp hk hU hV hr hl hx
  exact ⟨L,K,hL,fun z hz => by rw [e.agrees hz,hm z],G,x,β,hx,hl',hs⟩

end LeanLibrary.Tuning
