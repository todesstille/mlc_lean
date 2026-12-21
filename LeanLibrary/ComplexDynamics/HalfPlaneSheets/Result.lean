module

public import LeanLibrary.ComplexDynamics.HalfPlaneSheets.Overlap

/-! HalfPlaneSheets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HalfPlaneSheets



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

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

/-- The extension is one-to-one on the universal cover, although the
exterior point map itself has imaginary period one. -/
structure Full (d : Family c p M V G) (B : ℂ → ℂ) : Prop where
  sheet : Sheet c p M V H₊ (point G) d.val.1 B
  inj : InjOn B H₊
  eq : EqOn B (branch d) slit

theorem Full.unique (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hb : Full d B) (hd : Full d D) : EqOn B D H₊ := by
  intro z hz
  have ha : 1 ≤ |z.im|+1 := by linarith [abs_nonneg z.im]
  have hu {A : ℂ → ℂ} (h : Full d A) : OnBand d (|z.im|+1) A :=
    ⟨ha,⟨h.sheet.analytic.mono (included _),fun w hw => h.sheet.hit w (included _ hw)⟩,
      h.inj.mono (included _),h.eq⟩
  exact OnBand.equal h hc (hu hb) (hu hd) ⟨choose_band hz,choose_band hz⟩

theorem full (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hp : 0 < p) (d : Family c p M V G) :
    ∃ B, Full d B := by
  choose! A ha using fun r hr => on_band h hc hu hv hm hp d (r:=r) hr
  let B := fun z : ℂ => A (|z.im|+1) z
  have he (r : ℝ) (hr : 1 ≤ r) : EqOn B (A r) (band r) := by
    intro z hz
    exact OnBand.equal h hc (ha (|z.im|+1) (by linarith [abs_nonneg z.im])) (ha r hr)
      ⟨choose_band hz.1,hz⟩
  refine ⟨B,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    have hr : 1 ≤ |z.im|+1 := by linarith [abs_nonneg z.im]
    have hb := choose_band (z:=z) hz
    exact ((ha _ hr).sheet.analytic z hb).congr
      ((he _ hr).symm.eventuallyEq_of_mem ((opened _).mem_nhds hb))
  · intro z hz
    exact (ha (|z.im|+1) (by linarith [abs_nonneg z.im])).sheet.hit _ (choose_band hz)
  · intro z hz w hw hzw
    let r := max (|z.im|+1) (|w.im|+1)
    have hr : 1 ≤ r := le_trans (by linarith [abs_nonneg z.im]) (le_max_left ..)
    have h₁ : z ∈ band r := nested (le_max_left ..) (choose_band hz)
    have h₂ : w ∈ band r := nested (le_max_right ..) (choose_band hw)
    exact (ha r hr).inj h₁ h₂ (((he r hr h₁).symm.trans hzw).trans (he r hr h₂))
  · exact ((he 1 le_rfl).mono (in_band le_rfl)).trans (ha 1 le_rfl).eq

end LeanLibrary.HalfPlaneSheets
