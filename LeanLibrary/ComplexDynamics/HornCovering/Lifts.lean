module

public import LeanLibrary.ComplexDynamics.HornCovering.DiskLift

/-! HornCovering — Lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornCovering

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

theorem lift_horn (ho : IsOpen U) (hc : Convex ℝ U)
    (hg : AnalyticOnNhd ℂ g U) (hm : MapsTo g U free)
    (hx : x ∈ U) (ht : t ∈ region) (he : horn t = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ h x = t ∧
      MapsTo h U region ∧ ∀ z ∈ U, horn (h z) = g z := by
  have ha : AnalyticOnNhd ℂ phi (phi ⁻¹' free) := by
    rw [incoming_domain]
    exact incoming_holo.mono inter_subset_left
  have hh : MapsTo (fun z => g z + 1) U free := fun z hz => by
    change turn (g z + 1) ≠ 1
    rw [AbelSeam.turn_shift]; exact hm hz
  have hi : phi (trace t) = g x + 1 := by
    rw [(phi_near ht).self_of_nhds,← he,horn,sub_add_cancel]
  obtain ⟨G,hG,hx',hm',h'⟩ := lift_convex ho hc incoming_cover ha
    (hg.add analyticOnNhd_const) hh hx hi
  rw [incoming_domain] at hm'
  obtain ⟨H,hH,hx'',hm'',h''⟩ := lift_convex ho hc outgoing_cover
    (LavaursFibers.first_entire.mono (subset_univ _)) hG hm' hx hx'.symm
  refine ⟨H,hH,hx'',fun z hz => (hm'' hz).1,fun z hz => ?_⟩
  have hp := h' z hz
  rw [(phi_near (hm' hz).1).self_of_nhds] at hp
  rw [horn,h'' z hz,hp,Pi.add_apply,add_sub_cancel_right]

theorem lift_turn (ho : IsOpen U) (hc : Convex ℝ U)
    (hg : AnalyticOnNhd ℂ g U) (hm : ∀ z ∈ U, g z ≠ 0)
    (hx : x ∈ U) (he : turn t = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ h x = t ∧ ∀ z ∈ U, turn (h z) = g z := by
  obtain ⟨H,hH,hx',_,h'⟩ := lift_convex ho hc Complex.isCoveringMapOn_exp
    (fun z _ => (Complex.differentiable_exp.analyticAt z)) hg hm hx (show cexp (kappa*t) = g x from he)
  refine ⟨fun z => H z / kappa, hH.div_const, ?_,fun z hz => ?_⟩
  · dsimp only
    rw [hx',mul_div_cancel_left₀ _ kappa_size.2.2]
  · rw [turn,mul_div_cancel₀ _ kappa_size.2.2,h' z hz]

def regular_values : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

theorem lift_projected (ho : IsOpen U) (hc : Convex ℝ U)
    (hg : AnalyticOnNhd ℂ g U) (hm : MapsTo g U regular_values)
    (hx : x ∈ U) (hy : y ∈ projected) (he : renorm y = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ h x = y ∧
      MapsTo h U (turn '' region) ∧ ∀ z ∈ U, renorm (h z) = g z := by
  rcases hy with rfl|⟨t,ht,rfl⟩
  · exact ((hm hx).1 (he.symm.trans renorm_zero)).elim
  rw [semiconjugacy ht] at he
  obtain ⟨G,hG,hx',h'⟩ := lift_turn ho hc hg (fun z hz => (hm hz).1) hx he
  have ha : MapsTo G U free := fun z hz => by
    change turn (G z) ≠ 1
    rw [h' z hz]; exact (hm hz).2
  obtain ⟨H,hH,hx'',hm'',h''⟩ := lift_horn ho hc hG ha hx ht hx'.symm
  exact ⟨turn ∘ H,turn_jet.1.comp hH (mapsTo_univ _ _),congrArg turn hx'',
    fun _ hz => mem_image_of_mem _ (hm'' hz),fun z hz => by
      rw [comp_apply,semiconjugacy (hm'' hz),h'' z hz,h' z hz]⟩

end LeanLibrary.HornCovering
