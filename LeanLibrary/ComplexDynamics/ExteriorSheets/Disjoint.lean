module

public import LeanLibrary.ComplexDynamics.ExteriorSheets.Time

/-! ExteriorSheets — Disjoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

theorem unique_turn {t s : ℝ} (ht : t ∈ Ico 0 (2*Real.pi))
    (hs : s ∈ Ico 0 (2*Real.pi)) {j : ℤ} (he : t + j*(2*Real.pi) = s) : j = 0 := by
  have hp : 0 < 2*Real.pi := by positivity
  have h₀ := (floor_strip (a := t) hp 0).mp (by simpa using ht)
  have hj := (floor_strip (a := t) hp (-j)).mp (by rw [Int.cast_neg,neg_mul,sub_neg_eq_add,he];exact hs)
  omega

theorem separate (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a) :
    Separate M (domain (c := c) (p := p) (M := M) (V := V) (G := G)) := by
  rintro i j z ⟨l,d⟩ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hh := (sheet j).hit _ (in_slit hy)
  rw [he,shift,← add_assoc] at hh
  obtain ⟨ht,rfl,rfl⟩ := same_residue h hx hy i.property.1 j.property.1
    ((sheet i).hit _ (in_slit hx)) ((turns d).mp hh)
  have hg := translated (sheet i) d
  rw [ht] at hg
  have he' : branch i x+d*vertical = branch j x := by simpa [shift] using he.symm
  have hw : branch i anchor+d*vertical = branch j anchor :=
    common (target h hc) hv hm hg (sheet j) (in_slit hx) he' (in_slit in_polygon)
  rw [based,based] at hw
  have hd : d = 0 := unique_turn i.property.2.1 j.property.2.1
    (by simpa [vertical] using congrArg Complex.im hw)
  subst d
  simp only [Int.cast_zero,zero_mul,add_zero] at hw
  exact ⟨Subtype.ext (Prod.ext ht hw),rfl⟩

theorem open_domain (h : ExteriorChart c G) (i : Family c p M V G) : IsOpen (domain i) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have ha := (sheet i).analytic x (in_slit hx)
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨polygon,open_polygon.mem_nhds hx,((sheet i).injective (slit_injective h)).mono in_slit⟩
  rw [← ha.hasStrictDerivAt.map_nhds_eq hd]
  exact image_mem_map (open_polygon.mem_nhds hx)

theorem countable (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a) :
    Countable (Family c p M V G) := by
  have hd : (univ : Set (Family c p M V G)).PairwiseDisjoint domain := by
    intro i _ j _ hne
    rw [Function.onFun,disjoint_left]
    exact fun z hz hz' => hne (separate h hc hv hm (k := 0) hz
      (by rw [shift_zero,add_zero];exact hz')).1
  exact countable_univ_iff.mp (Set.PairwiseDisjoint.countable_of_isOpen hd (fun i _ => open_domain h i)
    fun i _ => ⟨_,anchor,in_polygon,rfl⟩)

end LeanLibrary.ExteriorSheets
