module

public import LeanLibrary.ComplexDynamics.RotationTree.Scale

/-! Induction at the actual satellite components, retaining the physical label. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

structure Charted (p n : ℕ) (V : Set ℂ) (r : ℝ) (P : ℂ → ℂ) : Prop where
  node : Node p V (targetR r) P
  bounds : Bounds P (targetR r) p n
  support : P = id ∨ ∃ F Ω α, Model F Ω r α ∧ P = gamma F r α

theorem base_chart (r : ℝ) : Charted 1 0 mainCardioid r id :=
  ⟨start _,by intro x _ y _;simp,Or.inl rfl⟩

theorem Charted.append (h : Charted p n V r P) (b₀ : Setup C l μ r K)
    (hw : LargeList K (m::L)) : ∃ F Ω, Model F Ω r (P ∘ fractions (m::L)) := by
  rcases h.support with rfl|⟨F,Ω,α,d,rfl⟩
  · exact first_block b₀.regime hw
  exact new_block b₀.regime d hw

def Written (K : ℝ) (θ : ℚ) :=
  ∃ (m : ℤ) (w : List ℤ), LargeList K (m::w) ∧ ratio (m::w) = θ

theorem Charted.child (h : Charted p n V r P) (b₀ : Setup C l μ r K)
    (ht : Written K θ)
    (hs : RationalAttachments.Step p θ.den V θ (D,c)) :
    ∃ Q, Charted (p*θ.den) (n+1) D r Q ∧ param (Q 0) = c ∧
      Q 0 = P (θ:ℂ) := by
  obtain ⟨m,L,hw,rfl⟩ := ht
  obtain ⟨F,Ω,d⟩ := h.append b₀ hw
  obtain ⟨hv,hr⟩ := small_first b₀.large (target_pos d.angles.pos) b₀.fits hw
  obtain ⟨a,H,rfl,e,hh⟩ := h.node.physical
  obtain ⟨a₀,J,he,e',hc,hj⟩ := aligned h.node.period e (order hv) hs
  have ha := exact_block h.node.period e e' hv hj h.node.analytic hr hh d
  have hx : gamma F r (P ∘ fractions (m::L)) 0 = P (ratio (m::L)) :=
    d.jet.1.trans (congrArg P (center _))
  have hk := ha (show (0:ℂ) ∈ upper (targetR r) from
    ⟨mem_ball_self (target_pos d.angles.pos),by simp⟩)
  rw [comp_apply,comp_apply,turn_jet.2.1,hc] at hk
  exact ⟨_,⟨⟨Nat.mul_pos h.node.period (ratio _).den_pos,d.log_disk.analytic,
    d.log_disk.injective,a₀,J,he,e',ha⟩,extend_bounds b₀ h.bounds hw d,
    Or.inr ⟨F,Ω,_,d,rfl⟩⟩,hk,hx⟩

theorem actual_chart (h : FromMain ang (mH,roots)) (b₀ : Setup C l μ r K)
    (hw : ∀ i < n, Written K (ang i)) :
    ∃ P, Charted (chainPeriod ang n) n (mH n) r P ∧
      ∀ i, n = i+1 → param (P 0) = roots i := by
  induction n with
  | zero =>
    rw [show mH 0 = mainCardioid from h.1]
    exact ⟨_,base_chart _,by intro i hi;omega⟩
  | succ n ih =>
    obtain ⟨P,d,_⟩ := ih (fun i hi => hw i (by omega))
    obtain ⟨Q,hq,he,_⟩ := d.child b₀ (hw n (by omega)) (h.2.attaches n)
    exact ⟨Q,hq,fun i hi => by rw [show i = n by omega];exact he⟩

end LeanLibrary.RotationTree
