module

public import LeanLibrary.ComplexDynamics.SignedFatouSheet.Cylinder

/-! SignedFatouSheet — Open. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedFatouSheet

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

theorem fixed_side (fp : Inputs F Ω A S δ) (hp : p ∈ S) (s : ℂ) :
    ∀ᶠ q in 𝓝 p, project (A q) s = project (A p) s := by
  obtain ⟨U,hu,hp',hU,hd⟩ := sign_pieces fp hp
  filter_upwards [hu.mem_nhds hp'] with q hq
  funext w
  rcases hd with hd|hd
  · simp only [project,ite_eq_left (SectorAtlas.positive (fp.sectorial _ hp).1 (hd p hp')),
      ite_eq_left (SectorAtlas.positive (fp.sectorial _ (hU hq)).1 (hd q hq))]
  have hl (x) (hx : x ∈ U) : ¬ 0 < (A x).re := by linarith [hd x hx,abs_nonneg (A x).im]
  simp only [project,ite_eq_right (hl q hq),ite_eq_right (hl p hp')]

theorem project_neighborhood (fp : Inputs F Ω A S δ) (hp : p ∈ S) (hs : Sign s)
    {T : Set (ℂ × ℂ)} (ht : T ∈ 𝓝 (p,w)) :
    (fun q : ℂ × ℂ => (q.1,project (A q.1) s q.2)) '' T ∈ 𝓝 (p,project (A p) s w) := by
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨ha,hd⟩ := analytic_project (A p) w hs
  have hh : project (A p) s '' V ∈ 𝓝 (project (A p) s w) := by
    rw [← ha.hasStrictDerivAt.map_nhds_eq hd]
    exact image_mem_map hv
  refine mem_nhds_prod_iff.mpr ⟨_,inter_mem hu (fixed_side fp hp s),_,hh,?_⟩
  rintro ⟨q,y⟩ ⟨⟨hq,he⟩,x,hx,rfl⟩
  exact ⟨(q,x),h ⟨hq,hx⟩,Prod.ext rfl (congrFun he x)⟩

def Total (S : Set ℂ) (D : ℂ → Set ℂ) := {q : ℂ × ℂ | q.1 ∈ S ∧ q.2 ∈ D q.1}

/-- No restriction is imposed on the integer representative of a point.
The unit section used for the proof is strictly inside the dynamic strip. -/
theorem open_range (fp : Inputs F Ω A S δ) (hs : Sign s)
    (hy : Sheet G (strip A S C)) (hC : ∀ p ∈ S, 2 < |(A p)⁻¹.re|-C)
    (hi : IsOpen (Total S D)) {H : ℂ → Set ℂ} (hn : ∀ p ∈ S, (0:ℂ) ∉ H p)
    (he : ∀ p ∈ S, ∀ w ∈ OrbitComparison.band (|(A p)⁻¹.re|-C+1),
      project (A p) s w ∈ H p ↔ G p w ∈ D p) :
    IsOpen (Total S H) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  change z ∈ H p at hz
  obtain ⟨w,hl,hr,rfl⟩ := full_representative (A p) hs (show z ≠ 0 from
    fun h => hn _ hp (h ▸ hz))
  have sub (q v : ℂ) (hv : v ∈ strip A S C q) :
      v ∈ OrbitComparison.band (|(A q)⁻¹.re|-C+1) := ⟨hv.2.1.le,hv.2.2.le⟩
  have hw : w ∈ strip A S C p := ⟨hp,by linarith,by linarith [hC p hp]⟩
  have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1,G q.1 q.2)) (p,w) :=
    continuousAt_fst.prodMk_nhds (hy.joint hw)
  have ht := hc.preimage_mem_nhds (hi.mem_nhds
    (show (p,G p w) ∈ Total S D from ⟨hp,(he p hp _ (sub _ _ hw)).mp hz⟩))
  apply mem_of_superset (project_neighborhood fp hp hs
    (inter_mem (hy.domain p w hw) ht))
  rintro _ ⟨⟨q,v⟩,⟨hv,_,hD⟩,rfl⟩
  exact ⟨hv.1,(he q hv.1 v (sub q v hv)).mpr hD⟩

end LeanLibrary.SignedFatouSheet
