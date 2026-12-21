module

public import LeanLibrary.ComplexDynamics.CenterContact.Velocity

/-! CenterContact — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterContact

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

theorem disk_control (hq : 1 < θ.den)
    (hs : Step 1 θ.den mainCardioid θ (D,param θ))
    (hg : Inside θ.den D θ g) :
    ∀ z ∈ disk, (g z).im ≤ 0 ∧ g z ≠ 0 := by
  obtain ⟨S,_,e,_,hi,_⟩ := containing_sheet Nat.one_pos hq hs
  intro z hz
  have hh := e.domain (hi (hg.physical z hz).1)
  constructor
  · by_contra! h
    apply hh.1.2
    rw [cardioid_image]
    exact ⟨_,turn_inside h,rfl⟩
  intro h
  apply hh.2
  rw [h,param,cardioidParam,turn_jet.2.1]
  norm_num

/-- All rational primary attachments, without a lower bound on
the denominator beyond nontriviality. -/
theorem center_angle (hq : 1 < θ.den)
    (hs : Step 1 θ.den mainCardioid θ (D,param θ))
    (hg : Inside θ.den D θ g) :
    ‖g 0-θ‖ ≤ 1/(Real.pi*(θ.den:ℝ)^2) := by
  have hd := ((primary_velocity hq hs hg).sub_const (θ:ℂ)).const_mul I
  have hh := disk_control hq hs hg
  have hf : DifferentiableOn ℂ (fun z => I * (g z-θ)) disk :=
    (hg.analytic.differentiableOn.sub_const _).const_mul _
  have hx := center_bound hf (fun z hz => by simpa using (hh _ hz).1)
    (by rw [hg.anchor,sub_self,mul_zero]) hd
  rw [norm_mul,norm_I,one_mul,norm_mul,norm_I,one_mul,norm_div,norm_neg,norm_one,norm_mul,
    norm_pow,Complex.norm_natCast,kappa,norm_mul,norm_I,mul_one,norm_mul,norm_ofNat,norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hx
  exact hx.trans (le_of_eq (by ring))

/-- The reciprocal displacement at the center is bounded using the
derivative of the reciprocal chart itself. -/
theorem center_phase (hn : 0 < n)
    (hs : Step 1 (n+1) mainCardioid (entry n) (D,param (root n)))
    (hg : Inside (n+1) D (root n) g) :
    ‖phase n g 0+1‖ ≤ 1/Real.pi := by
  have hv : 1 < (entry n).den := by rw [entry_den];omega
  rw [← entry_den,← entry_cast] at hs hg
  have he := primary_velocity hv hs hg
  have hh := disk_control hv hs hg
  rw [entry_den] at he hg
  rw [entry_cast] at hg
  have hr : root n ≠ 0 := inv_ne_zero (by exact_mod_cast (show n+1 ≠ 0 by omega))
  have hd := (((he.inv (by rwa [hg.anchor])).const_sub (n:ℂ)).add_const 1).const_mul I
  have hf : DifferentiableOn ℂ (fun z => I*(phase n g z+1)) disk :=
    ((differentiableOn_const _).sub
      (hg.analytic.differentiableOn.inv (fun z hz => (hh _ hz).2)) |>.add_const _).const_mul _
  have hu (z) (hz : z ∈ disk) : 0 ≤ (I*(phase n g z+1)).re := by
    simp only [phase,I_mul_re,add_im,sub_im,natCast_im,inv_im,one_im,add_zero,zero_sub,neg_neg]
    exact div_nonneg (neg_nonneg.mpr (hh _ hz).1) (normSq_nonneg _)
  have hi : phase n g 1 = -1 := by rw [phase,hg.anchor,root,inv_inv];ring
  have hx := center_bound hf hu (by rw [hi];ring) hd
  have hv' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  rw [hg.anchor,root,Nat.cast_succ,inv_pow,div_inv_eq_mul] at hx
  have hk := kappa_size.2.2
  have hp : -(-(-1 / (kappa * ((n:ℂ)+1)^2))*((n:ℂ)+1)^2) = -1/kappa := by
    field_simp
  rw [hp,norm_mul,norm_I,one_mul,norm_mul,norm_I,one_mul,norm_div,norm_neg,norm_one,kappa,
    norm_mul,norm_I,mul_one,norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at hx
  exact hx.trans (le_of_eq (by ring))

theorem primary_center (hq : 1 < θ.den)
    (hs : Step 1 θ.den mainCardioid θ (D,a)) :
    param θ = a ∧ ∃ g, Inside θ.den D θ g ∧
      ‖g 0-θ‖ ≤ 1/(Real.pi*(θ.den:ℝ)^2) := by
  obtain ⟨c,H,hc,e,he⟩ := (RotationTree.start (‖(θ:ℂ)‖+1)).physical
  have hh := hs
  rw [hc] at hh
  obtain ⟨b,G,rfl,e',h₁,he'⟩ := aligned Nat.one_pos e hq hh
  have ha : param θ = a := by
    have hu := he (show (θ:ℂ) ∈ upper (‖(θ:ℂ)‖+1) from
      ⟨mem_ball_zero_iff.mpr (lt_add_one _),by simp⟩)
    exact hu.trans (he'.symm.trans h₁)
  rw [← ha] at hs h₁
  obtain ⟨S,f,E,hf,hi,hx⟩ := containing_sheet Nat.one_pos hq hs
  have hz : (0:ℂ) ∈ disk := mem_ball_self zero_lt_one
  have hp (w) (hw : w ∈ disk) : param ((f ∘ G) w) = G w := E.inverse _ (hi (e'.inside.backward hw))
  obtain ⟨hd,hj⟩ := lift_regular E e' hi
  have hg : Inside θ.den (region (1*θ.den) b) θ (f ∘ G) := by
    refine ⟨hd,hj,by rw [comp_apply,h₁,hf],?_,?_,?_⟩
    · rw [← h₁] at hx
      exact (E.continuous _ hx).comp
        (e'.analytic 1 (mem_closedBall_zero_iff.mpr norm_one.le)).continuousAt
    · intro w hw
      rw [hp w hw]
      refine ⟨e'.inside.backward hw,?_⟩
      simpa only [one_mul] using e'.inside.right hw
    · rw [hp 0 hz]
      simpa only [one_mul] using (critical_center (by have := θ.den_pos; omega : 0 < 1*θ.den)
        (e'.inside.locus_subset (e'.inside.backward hz)) (fun _ hw => mu_eq hw)).mp (e'.inside.right hz)
  exact ⟨ha,_,hg,center_angle hq hs hg⟩

end LeanLibrary.CenterContact
