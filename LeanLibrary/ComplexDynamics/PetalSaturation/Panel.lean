module

public import LeanLibrary.ComplexDynamics.PetalSaturation.Descent

public import LeanLibrary.ComplexDynamics.CommonPetal.Result

/-! PetalSaturation — Panel. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalSaturation

open Complex Function Set Filter Metric Topology
open LeanLibrary.InouShishikura LeanLibrary.FatouStrip LeanLibrary.CylinderGerm
open LeanLibrary.CylinderOrbit LeanLibrary.PetalProjection LeanLibrary.CylinderProjection
open LeanLibrary.LogarithmicRotation LeanLibrary.CubicLog

variable {x y s b : ℂ} {f F φ : ℂ → ℂ} {V E S : Set ℂ} {l n : ℕ}
variable {p : PetalData f V}
open LeanLibrary.SheetVertex LeanLibrary.InouShishikuraDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.PetalExtension LeanLibrary.CriticalInverse
open LeanLibrary.LocatedReturn LeanLibrary.AlignedReturn LeanLibrary.CommonPetal
variable {U : ℂ → ℂ} {a w : ℂ} {B : ℝ}

theorem signed_panel (hh : Based f V) (hs : Sign s)
    (hd : Panel f V a s l B U φ) :
    ∃ p : PetalData (twist f (turn a)) (source V a), p.width = B ∧
      (∀ w : ℂ, 1 ≤ w.re → p.inv w = U w) ∧ Output p s (angle f a s) l φ := by
  obtain ⟨G,hG⟩ := principal_exists hh
  obtain ⟨p,hp,hi,_⟩ := realize hd.clear hG
  have hu : ∀ w : ℂ, 1 ≤ w.re → p.inv w = U w := fun w hw => by rw [hi,right_value hw]
  obtain ⟨E',hF,hφ⟩ := hd.atlas
  refine ⟨p,by linarith,hu,hs,hφ.normal,hφ.jet.1,hφ.jet.2,?_⟩
  intro x hx hn
  obtain ⟨i,w,hw,hc,hz,he,hx',ht⟩ := hF.resolve hφ hx hn
  obtain ⟨⟨hy,hy'⟩,hv,hv'⟩ := locate hF hp hu hw
  refine ⟨U w,⟨hv,by rw [hv'];exact hw.1⟩,?_,?_⟩
  · rw [CylinderGerm.read,hv'];exact hx'.symm
  intro u hsec hu'
  have hgerm := panel_germ hF hp hu hφ hw hc (by rwa [← he])
  refine prepend hs hsec hy ?_ ?_ ?_ ?_ ht hgerm
  · rw [hy'];exact hz.1
  · rw [CylinderGerm.read,hy',hu'];exact he.symm
  · rw [hy'];linarith [hz.2,hp]
  · rw [hy'];linarith [(before_after hF hw).2,hp]

end LeanLibrary.PetalSaturation
