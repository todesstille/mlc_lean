module

public import LeanLibrary.ComplexDynamics.RotationOutlet.Window

/-! RotationOutlet — Enter. -/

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

theorem Ready.inputs (h : Ready C r k j) (b : Settings d L R Y l μ C δ r K)
    (e : Model F Ω r α) :
    Inputs (F ∘ chi F r) (Ω ∘ chi F r) (chi F r) (patch k j) δ := by
  have hr := e.angles.pos
  have hm (z) (hz : z ∈ patch k j) := (inverse_data e.inverse).1 (h.member hr hz)
  have hc := e.inverse.analytic.mono fun _ hz => h.member hr hz
  refine ⟨patch_open k j,fun _ hz => e.disk.based _ (hm _ hz),?_,hc,
    fun _ hz => ball_subset_ball b.fits (h.phase_bound e hz).1,fun _ hz =>
      (h.phase_bound e hz).2.1⟩
  rintro ⟨q,x⟩ ⟨hq,hx⟩
  exact (e.disk.holomorphic.joint (chi F r q,x) ⟨hm q hq,hx⟩).comp
    (f := fun u : ℂ × ℂ => (chi F r u.1,u.2))
    (((hc q hq).comp (x := (q,x)) (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)

def abel (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ)
    (r C : ℝ) (k : ℤ) (j : ℕ) (s : ℂ) :=
  coord Y (F ∘ chi F r) (Ω ∘ chi F r) (chi F r) (patch k j) C s

def cylinderMap (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ)
    (r C : ℝ) (k : ℤ) (j : ℕ) (s : ℂ) :=
  SignedOutgoing.read Y (F ∘ chi F r) (Ω ∘ chi F r) (chi F r) (patch k j) C s

def target (f : ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  ‖reciprocal f z+16*j‖ ≤ (j:ℝ)/4

theorem Ready.enters (h : Ready C r k j) (b : Settings d L R Y l μ C δ r K)
    (e : Model F Ω r α) (hs : Sign s) (hp : p ∈ patch k j)
    (hz : target (F (chi F r p)) j z) :
    z ∈ available Y (F ∘ chi F r) (Ω ∘ chi F r) (chi F r) (patch k j) C s p ∧
    ‖abel Y F Ω r C k j s p z - OutgoingStripDisk.center (k.natAbs-16*j)‖ ≤ 5*(j:ℝ) := by
  have ht := (h.phase_bound e hp).2.2
  have ht' : phase (k.natAbs-16*j) (chi F r p) ∈ zone j := by
    rw [zone,mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    linarith [h.positive]
  have hx : ‖reciprocal ((F ∘ chi F r) p) z-phase (k.natAbs-16*j) (chi F r p)‖ ≤ (j:ℝ)/2 := by
    have hh := norm_sub_le_of_le hz ht
    rw [add_sub_add_right_eq_sub] at hh
    exact hh.trans (by linarith)
  obtain ⟨hu,hd⟩ := locate b.pick (h.inputs b e) hs hp h.time ht' hx
  exact ⟨hu,hd.trans (by linarith [h.positive])⟩

end LeanLibrary.RotationOutlet
