module

public import LeanLibrary.ComplexDynamics.RotationOutlet.Enter

/-! RotationOutlet — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationOutlet

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CriticalShot LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit
open LeanLibrary.NormalizedTransit LeanLibrary.OrbitComparison LeanLibrary.CommonPetal
open LeanLibrary.InouShishikuraDomain LeanLibrary.ParabolicInfinity

variable {f U φ : ℂ → ℂ} {a s z w t : ℂ} {j m n l : ℕ} {V : Set ℂ} {B C : ℝ}

open LeanLibrary.OutgoingStripDisk
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SignedOrbit
open LeanLibrary.FamilyReturn LeanLibrary.CoherentPanel LeanLibrary.ExteriorCylinder
open LeanLibrary.SignedFatouSheet LeanLibrary.LiftSeam LeanLibrary.SheetVertex
open scoped ComplexConjugate
variable {d : Profile} {μ δ : ℝ} {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.MovingFlight LeanLibrary.PetalExtension LeanLibrary.PetalSaturation
variable {F : ℂ → ℂ → ℂ} {A X : ℂ → ℂ} {Ω : ℂ → Set ℂ} {S : Set ℂ} {p : ℂ}

open LeanLibrary.SignedOutgoing
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.LiftedFamily
open LeanLibrary.RotationInverse LeanLibrary.SignedOutgoing
variable {r K T : ℝ} {k : ℤ} {α : ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LocalExteriorLift
variable {D : ℂ → Set ℂ} {W : List (ℂ × ℤ)}

theorem Ready.regular (h : Ready C r k j) (b : Settings d L R Y l μ C δ r K)
    (e : Model F Ω r α) (hs : Sign s) (hp : p ∈ patch k j)
    (hz : target (F (chi F r p)) j z) :
    AnalyticAt ℂ (uncurry (abel Y F Ω r C k j s)) (p,z) ∧
    AnalyticAt ℂ (uncurry (cylinderMap Y F Ω r C k j s)) (p,z) :=
  read_joint b.pick (h.inputs b e) hs (h.enters b e hs hp hz).1

theorem Ready.exterior (h : Ready C r k j) (b : Settings d L R Y l μ C δ r K)
    (g : Generated R Y r K W F Ω α D) (hs : Sign s) (hp : p ∈ patch k j)
    (hz : target (F (chi F r p)) j z) :
    let a := chi F r p
    cylinderMap Y F Ω r C k j s p z ∈ output Y (F a) (Ω a) a s (D a) ↔ z ∈ D a := by
  have c := g.control b
  have ht := (h.phase_bound c.model hp).1
  exact membership b.pick (h.inputs b c.model) hs b.margin hp (b.window ht)
    (c.escape _ (ball_subset_ball (half_le_self b.radius.pos.le) ht)) (h.enters b c.model hs hp hz).1

/-- An integral reading at an exterior target is a parameter outside M.
The integer is free and can change between targets. -/
theorem Ready.shoot (h : Ready C r k j) (b : Settings d L R Y l μ C δ r K)
    (g : Generated R Y r K W F Ω α D) (hs : Sign s) (hp : p ∈ patch k j)
    (hz : target (F (chi F r p)) j z) (hx : z ∈ D (chi F r p))
    (hi : ∃ n : ℤ, abel Y F Ω r C k j s p z = n) :
    gamma F r α p ∉ RotationSheets.baseSet := by
  obtain ⟨n,hn⟩ := hi
  have c := g.control b
  have ht := (h.phase_bound c.model hp).1
  have ha := ball_subset_ball (half_le_self b.radius.pos.le) ht
  have hE := (h.exterior b g hs hp hz).mpr hx
  have he : cylinderMap Y F Ω r C k j s p z = criticalValue := by
    change project (chi F r p) s (abel Y F Ω r C k j s p z) = criticalValue
    rw [hn,← zero_add (n:ℂ),project_period _ _ hs,formula _ _ hs]
    simp [cylinder,CylinderProjection.factor]
  rw [he] at hE
  exact (descend b.pick (c.model.disk.based _ ha) (ball_subset_ball b.fits ht)
    (b.window ht) (h.phase_bound c.model hp).2.1 hs b.margin (c.escape _ ha)).1.mark.mp hE

end LeanLibrary.RotationOutlet
