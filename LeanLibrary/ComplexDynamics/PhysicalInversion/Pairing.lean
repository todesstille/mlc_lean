module

public import LeanLibrary.ComplexDynamics.PhysicalInversion.Analytic

/-! PhysicalInversion — Pairing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalInversion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

def chart (Φ : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) := Φ.symm ∘ point G
def chamber (Φ : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) := chart Φ G '' polygon
def marking (Φ : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) := invFunOn (chart Φ G) polygon

theorem maps (Φ : ℂ ≃ₜ ℂ) (h : ExteriorChart e G) (hz : z ∈ polygon) :
    map (chart Φ G) (𝓝 z) = 𝓝 (chart Φ G z) := by
  rw [chart,← map_map,(point_analytic h hz.1).hasStrictDerivAt.map_nhds_eq
    (point_regular h hz.1),Homeomorph.map_nhds_eq]
  rfl

theorem chamber_open (Φ : ℂ ≃ₜ ℂ) (h : ExteriorChart e G) :
    IsOpen (chamber Φ G) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← maps Φ h hz]
  exact image_mem_map (open_polygon.mem_nhds hz)

theorem marked (Φ : ℂ ≃ₜ ℂ) (h : ExteriorChart e G) :
    LeftInvOn (marking Φ G) (chart Φ G) polygon := by
  apply InjOn.leftInvOn_invFunOn
  exact Φ.symm.injective.injOn.comp ((slit_injective h).mono in_slit) (mapsTo_univ ..)

def physical (Φ A : ℂ ≃ₜ ℂ) (i : Family e p M V G) :=
  A ∘ branch i ∘ marking Φ G

theorem pairing (h : ExteriorChart e G) (i : Family e p M V G) (hz : z ∈ polygon) :
    physical Φ A i (chart Φ G z) = A (branch i z) := by
  rw [physical,comp_apply,comp_apply,marked Φ h hz]

theorem range_eq (h : ExteriorChart e G) (Φ A : ℂ ≃ₜ ℂ) (i : Family e p M V G) :
    physical Φ A i '' chamber Φ G = A '' domain i := by
  rw [chamber,image_image,domain,image_image]
  exact image_congr (fun _ hz => pairing h i hz)

theorem physical_open (h : ExteriorChart e G) (Φ A : ℂ ≃ₜ ℂ) (i : Family e p M V G)
    (hx : x ∈ chamber Φ G) :
    map (physical Φ A i) (𝓝 x) = 𝓝 (physical Φ A i x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : physical Φ A i ∘ chart Φ G =ᶠ[𝓝 z] A ∘ branch i :=
    (open_polygon.eventually_mem hz).mono fun _ hw => pairing h i hw
  have hh := (sheet i).analytic z (in_slit hz)
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hh).mp
    ⟨polygon,open_polygon.mem_nhds hz,((sheet i).injective (slit_injective h)).mono in_slit⟩
  rw [← maps Φ h hz,map_map,map_congr he,← map_map,hh.hasStrictDerivAt.map_nhds_eq hd,
    Homeomorph.map_nhds_eq,pairing h i hz]

end LeanLibrary.PhysicalInversion
