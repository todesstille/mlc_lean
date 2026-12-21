module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Interior

/-! ReturnAltitude — Charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

def Inward (r : ℝ) (P : ℂ → ℂ) :=
  ∀ z ∈ ball (0:ℂ) (targetR r), Deep r z → param (P z) ∈ interior mandelbrotSet

theorem upper_inside (h : Node p V δ P) (hz : z ∈ ball (0:ℂ) δ) (hi : 0 < z.im) :
    param (P z) ∈ interior mandelbrotSet := by
  obtain ⟨a,H,rfl,e,hh⟩ := h.physical
  rw [show param (P z) = H (turn z) from hh (show z ∈ upper δ from ⟨hz,hi.le⟩)]
  exact locus_interior _ (e.inside.locus_subset (e.inside.backward (turn_inside hi)))

theorem fraction_upper (hw : Valid L) (hz : z ∈ ball (0:ℂ) 1) (hi : 0 < z.im) :
    0 < (fractions L z).im := by
  induction L with
  | nil => exact hi
  | cons m w ih =>
    obtain ⟨hm,h⟩ := valid_cons.mp hw
    have hg := gap hm (maps h hz)
    rw [fractions,comp_apply,fraction,inv_im,sub_im,intCast_im,zero_sub,neg_neg]
    exact div_pos (ih h) (normSq_pos.mpr (norm_pos_iff.mp (zero_lt_one.trans hg)))

theorem inward_child (h : Node p V (targetR r) P) (b₀ : Setup C l μ r K)
    (hw : LargeList K (m::L)) (d : Model F Ω r (P ∘ fractions (m::L))) :
    Inward r (gamma F r (P ∘ fractions (m::L))) := by
  intro z hz hd
  have hx : chi F r z ∈ ball (0:ℂ) 1 :=
    ball_subset_ball (d.angles.small.trans (by norm_num : (1:ℝ)/100 ≤ 1))
      ((inverse_data d.inverse).1 hz)
  have he := fraction_range b₀.large (target_pos d.angles.pos) b₀.fits hw hx
  have hv := (small_first b₀.large (target_pos d.angles.pos) b₀.fits hw).1
  exact upper_inside (z := fractions (m::L) (chi F r z)) h he (fraction_upper hv hx (reflected hd (d.inverse.value _ hz)))

theorem child_chart (h : Charted p n V r P) (b₀ : Setup C l μ r K) (ht : Written K θ)
    (hs : RationalAttachments.Step p θ.den V θ (D,c)) :
    ∃ Q, Charted (p*θ.den) (n+1) D r Q ∧ Inward r Q ∧ param (Q 0) = c := by
  obtain ⟨m,L,hw,rfl⟩ := ht
  obtain ⟨F,Ω,d⟩ := h.append b₀ hw
  obtain ⟨hv,hr⟩ := small_first b₀.large (target_pos d.angles.pos) b₀.fits hw
  obtain ⟨a,H,rfl,e,hh⟩ := h.node.physical
  obtain ⟨a₀,J,he,e',hc,hj⟩ := aligned h.node.period e (order hv) hs
  have ha := exact_block h.node.period e e' hv hj h.node.analytic hr hh d
  have hk := ha (show (0:ℂ) ∈ upper (targetR r) from
    ⟨mem_ball_self (target_pos d.angles.pos),by simp⟩)
  rw [comp_apply,comp_apply,turn_jet.2.1,hc] at hk
  exact ⟨_,⟨⟨Nat.mul_pos h.node.period (ratio _).den_pos,d.log_disk.analytic,
    d.log_disk.injective,a₀,J,he,e',ha⟩,extend_bounds b₀ h.bounds hw d,
    Or.inr ⟨F,Ω,_,d,rfl⟩⟩,inward_child h.node b₀ hw d,hk⟩

theorem inward_chart (h : FromMain ang (mH,roots)) (b₀ : Setup C l μ r K)
    (hw : ∀ i < n, Written K (ang i)) :
    ∃ P, Charted (chainPeriod ang n) n (mH n) r P ∧ Inward r P ∧
      ∀ i, n = i+1 → param (P 0) = roots i := by
  cases n with
  | zero =>
    rw [show mH 0 = mainCardioid from h.1]
    exact ⟨_,base_chart _,fun _ => inward (initial b₀.regime.1),by intro i hi;omega⟩
  | succ n =>
    obtain ⟨P,d,_⟩ := actual_chart h b₀ (n := n) (fun i hi => hw i (by omega))
    obtain ⟨Q,hq,hi,he⟩ := child_chart d b₀ (hw n (by omega)) (h.2.attaches n)
    exact ⟨Q,hq,hi,fun i hi' => by rw [show i = n by omega];exact he⟩

end LeanLibrary.ReturnAltitude
