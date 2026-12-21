module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentMatch

/-! Global preimages of closed components, propagated through rational satellite attachments. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains

/-- K is the complete preimage of D in multiplier coordinates. There
is no assumption on c, even at a point on the boundary of D. -/
structure ExactLift (α β : ℝ) (m : ℕ) (w : ℂ) (n : ℕ) (K D : Set ℂ) : Prop where
  source : IsComponent ((m+1)*n) K
  target : IsComponent n D
  fibers : ∀ F g : ℂ → ℂ, DiskChart ((m+1)*n) K F → DiskChart n D g →
    ∀ t ∈ closedDisk, ∀ c : ℂ, StraightensTo α β m w c (g t) ↔ c = F t

theorem ExactLift.preimage (h : ExactLift α β m w n K D) :
    {c | ∃ d ∈ closure D, StraightensTo α β m w c d} = closure K := by
  obtain ⟨F,hF⟩ := uniformization_closed h.source
  obtain ⟨g,hg⟩ := uniformization_closed h.target
  rw [← (chart_image hF).2.1,← (chart_image hg).2.1]
  ext c
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,he⟩
    exact ⟨t,ht,((h.fibers F g hF hg t ht c).mp he).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,mem_image_of_mem _ ht,(h.fibers F g hF hg t ht _).mpr rfl⟩

theorem ExactLift.unique (h : ExactLift α β m w n K D) (hd : d ∈ closure D) :
    ∃! c, StraightensTo α β m w c d := by
  obtain ⟨F,hF⟩ := uniformization_closed h.source
  obtain ⟨g,hg⟩ := uniformization_closed h.target
  obtain ⟨t,ht,rfl⟩ := (chart_image hg).2.1.symm.subset hd
  exact ⟨F t,(h.fibers F g hF hg t ht _).mpr rfl,fun c => (h.fibers F g hF hg t ht c).mp⟩

theorem cardioid_chart_root (hg : DiskChart 1 mainCardioid g) : g 1 = 1/4 := by
  have hx : (1:ℂ) ∈ closedDisk := by simp [closedDisk]
  have hc : (1/4:ℂ) ∈ closure mainCardioid :=
    closed_cardioid_image.subset ⟨1,hx,at_cusp⟩
  obtain ⟨t,ht,he⟩ := (chart_image hg).2.1.symm.subset hc
  by_cases hn : t = 1
  · exact hn ▸ he
  have hl := (hg.multiplier t ht hn _ hc).mpr he
  exact (hn (unique_label one_pos one_pos ht hx hl cusp_label).2).elim

theorem Seed.cardioid (h : Seed α β m w J) :
    ExactLift α β m w 1 J mainCardioid := by
  have ht := (component_iff (locus_eq _)).mp (cardioid_component fixed_locus)
  have hs : IsComponent ((m+1)*1) J := by rw [mul_one]; exact h.root.1
  refine ⟨hs,ht,fun F g hF hg t => h.disk_fibers (t:=t) one_pos hs h.capture ht hF hg ?_⟩
  rw [mul_one] at hF
  rw [cardioid_chart_root hg,root_chart_value h.root hF]
  intro c
  exact ⟨fun he => he.cusp.mp rfl,fun hc => Or.inl ⟨hc,rfl⟩⟩

theorem chart_joint {θ : ℚ} (hK : IsComponent n K) (hD : IsComponent (n*θ.den) D)
    (ht : 1 < θ.den) (hs : IsSatelliteRoot n K D θ c)
    (hF : DiskChart n K F) (hg : DiskChart (n*θ.den) D g) :
    F (rotation θ) = c ∧ g 1 = c := by
  have hp := positive hK
  have hu := (angle_order θ).norm'_eq_one (Rat.den_pos _).ne'
  have hv : rotation θ ∈ closedDisk := by simp [closedDisk,hu]
  refine ⟨(hF.multiplier _ hv ((angle_order θ).ne_one ht) _ hs.1.1).mp
    ((cycle_iff hp).mp hs.2),?_⟩
  obtain ⟨_,_,_,_,G,_,_,_,_,_,hG,_,_,_,_,_,he,_⟩ :=
    contact_of_intersection hK hD (lt_mul_of_one_lt_right hp ht) hs.1
  exact (chart_germ hg hG (by simp [closedDisk] : (1:ℂ) ∈ closedDisk)).eq_of_nhds.trans he

/-- The selected satellite attachment at any rational angle lifts,
and no extraneous preimages of its child are possible. -/
theorem ExactLift.child {θ : ℚ} {A B : Set ℂ}
    (h : ExactLift α β m w n K D) (hw : Seed α β m w J)
    (ht : 1 < θ.den) (hs : Step ((m+1)*n) θ.den K θ (A,c))
    (hu : Step n θ.den D θ (B,d)) :
    ExactLift α β m w (n*θ.den) A B := by
  have ha := (component_iff (locus_eq _)).mp hs.1
  have hb := (component_iff (locus_eq _)).mp hu.1
  have hv := (angle_order θ).norm'_eq_one (Rat.den_pos _).ne'
  have he : rotation θ ∈ closedDisk := by simp [closedDisk,hv]
  obtain ⟨F,hF⟩ := uniformization_closed h.source
  obtain ⟨g,hg⟩ := uniformization_closed h.target
  obtain ⟨f,hf⟩ := uniformization_closed ha
  obtain ⟨u,hU⟩ := uniformization_closed hb
  have hc := (chart_joint h.source ha ht hs.2 hF hf).1
  have hd := (chart_joint h.target hb ht hu.2 hg hU).1
  have hj := h.fibers F g hF hg _ he
  rw [hc,hd] at hj
  have hj' := (hj c).mpr rfl
  have hn : c ≠ w := by
    intro hx
    have hq := (cycle_iff (positive h.target)).mp hu.2.2
    rw [hj'.cusp.mpr hx] at hq
    exact (angle_order θ).ne_one ht
      (unique_label (positive h.target) one_pos he (by simp [closedDisk]) hq cusp_label).2
  have hi := capture_by_label hw.wake hw.front (hj'.source hw.wake) hn ha hs.2.1.2
    (positive h.source) he ((cycle_iff (positive h.source)).mp hs.2.2)
  have ha' : IsComponent ((m+1)*(n*θ.den)) A := by rw [← Nat.mul_assoc]; exact ha
  refine ⟨ha',hb,fun f' g' hf' hg' t =>
    hw.disk_fibers (t:=t) (positive hb) ha' hi hb hf' hg' ?_⟩
  rw [← Nat.mul_assoc] at hf'
  rw [(chart_joint h.source ha ht hs.2 hF hf').2,(chart_joint h.target hb ht hu.2 hg hg').2]
  exact hj

end LeanLibrary.Tuning
