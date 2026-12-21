module

public import LeanLibrary.ComplexDynamics.SignedFatouSheet.Open

public import LeanLibrary.ComplexDynamics.GreenContinuity.Result

/-! SignedFatouSheet — Result. -/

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

theorem start_open (r : ℝ) : IsOpen (Total (ball (0:ℂ) r) start) := by
  have hc : Continuous param := continuous_iff_continuousAt.mpr fun p =>
    (ReturnRecognition.param_analytic p).continuousAt
  have ht : Continuous (fun q : ℂ × ℂ => affine q.1 q.2) := by
    unfold affine scale turn
    fun_prop
  have hg := GreenContinuity.continuous_green_pair.comp ((hc.comp continuous_fst).prodMk ht)
  exact (isOpen_ball.preimage continuous_fst).inter (isOpen_ne_fun hg continuous_const)

theorem avoids (Y : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (E : Set ℂ) :
    (0:ℂ) ∉ output Y h V a s E := by
  have hh (U : ℂ → ℂ) (T : Set ℂ) : (0:ℂ) ∉ imageSet U s T := by
    rintro ⟨w,_,he,_⟩
    exact mul_ne_zero (by norm_num [criticalValue] : criticalValue ≠ 0)
      (Complex.exp_ne_zero _) he
  unfold output
  split
  · exact hh _ _
  change conj (0:ℂ) ∉ imageSet (opposite Y h V a s) s (reflectSet E)
  rw [map_zero]
  exact hh _ _

theorem next_open {α : ℂ → ℂ}
    (b : Settings d L R Y l μ C δ r K) (f : DiskFamily F Ω r)
    (hs : Sign s) (hm : K < |(m:ℝ)|) (h : Carries F Ω r α D)
    (hi : IsOpen (Total (ball (0:ℂ) r) D)) :
    let A := parameter F r s m
    IsOpen (Total (ball (0:ℂ) r) (newSet Y F Ω A s D)) := by
  intro A
  have e := b.step f hs hm
  have fp := e.chart.inputs b.radius f.holomorphic f.based b.fits
  have hh : IsOpen (Total (ball (0:ℂ) r) (D ∘ A)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have hc : ContinuousAt (fun q : ℂ × ℂ => (A q.1,q.2)) (p,z) :=
      ((e.chart.analytic _ hp).continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
    have ht : (A p,z) ∈ Total (ball (0:ℂ) r) D :=
      ⟨ball_subset_ball (half_le_self b.radius.pos.le) (e.chart.maps hp),hz⟩
    filter_upwards [hc.preimage_mem_nhds (hi.mem_nhds ht),
      (continuousAt_fst (p := (p,z))).preimage_mem_nhds (isOpen_ball.mem_nhds hp)] with q hq hq'
    exact ⟨hq',hq.2⟩
  exact open_range fp hs (signed_sheet b.pick fp hs)
    (fun p hp => b.margin.trans_le (e.result.width p hp)) hh
    (fun _ _ => avoids _ _ _ _ _ _) (advance b f hs hm h).2

end LeanLibrary.SignedFatouSheet
