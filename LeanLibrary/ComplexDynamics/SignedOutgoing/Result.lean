module

public import LeanLibrary.ComplexDynamics.SignedOutgoing.Entry

/-! SignedOutgoing — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOutgoing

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

def coord (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ)
    (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (s p : ℂ) :=
  invFunOn (inverse Y F Ω A s p) (strip A S C p)

def read (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ)
    (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (s p z : ℂ) :=
  project (A p) s (coord Y F Ω A S C s p z)

def available (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ)
    (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (s p : ℂ) :=
  inverse Y F Ω A s p '' strip A S C p

theorem read_joint (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (hs : Sign s)
    (hz : z ∈ available Y F Ω A S C s p) :
    AnalyticAt ℂ (uncurry (coord Y F Ω A S C s)) (p,z) ∧
    AnalyticAt ℂ (uncurry (read Y F Ω A S C s)) (p,z) := by
  have hc : AnalyticAt ℂ (uncurry (coord Y F Ω A S C s)) (p,z) :=
    HolomorphicCollar.inverse_analytic (signed_sheet e fp hs) hz
  have hp := (invFunOn_pos hz).1.1
  refine ⟨hc,?_⟩
  apply ((analytic_project (A p) _ hs).1.comp hc).congr
  filter_upwards [(continuousAt_fst (p := (p,z))).eventually (fixed_side fp hp s)] with q hq
  exact congrFun hq.symm _

theorem locate (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (hs : Sign s) (hp : p ∈ S)
    (g : Fits C j m) (ht : phase m (A p) ∈ zone j)
    (hz : ‖reciprocal (F p) z-phase m (A p)‖ ≤ (j:ℝ)/2) :
    z ∈ available Y F Ω A S C s p ∧
    ‖coord Y F Ω A S C s p z-center m‖ ≤
      8*(‖reciprocal (F p) z-phase m (A p)‖+(j:ℝ)/100) := by
  obtain ⟨w,_,hl,hr,he,hd⟩ := enter e (fp.based _ hp) (fp.small hp) (fp.sectorial _ hp)
    hs g ht hz
  have hw : w ∈ strip A S C p := ⟨hp,hl,hr⟩
  refine ⟨⟨w,hw,he⟩,?_⟩
  change inverse Y F Ω A s p w = z at he
  rw [← he,coord,((signed_sheet e fp hs).injective p).leftInvOn_invFunOn hw,he]
  exact hd

theorem membership {E : Set ℂ} {P : Prop} (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (hs : Sign s) (hμ : 2 < μ)
    (hp : p ∈ S) (hw : turn (A p) ∈ FixedPointSplitting.window)
    (hx : Exterior (twist (F p) (turn (A p))) (source (Ω p) (A p)) E P)
    (hz : z ∈ available Y F Ω A S C s p) :
    read Y F Ω A S C s p z ∈ output Y (F p) (Ω p) (A p) s E ↔ z ∈ E := by
  obtain ⟨h,h'⟩ := invFunOn_pos hz
  have hc := (descend e (fp.based _ hp) (fp.small hp) hw (fp.sectorial _ hp) hs hμ hx).2
    (coord Y F Ω A S C s p z) ⟨h.2.1.le,h.2.2.le⟩
  exact hc.trans (iff_of_eq (congrArg (· ∈ E) h'))

end LeanLibrary.SignedOutgoing
