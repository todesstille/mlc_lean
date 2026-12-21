module

public import LeanLibrary.ComplexDynamics.EscapePaths.TransitUniform

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}

/-- A nonzero value cannot be lost at the end of a continuation.
We use the disk at 1 on every sheet, including critical sheets. -/
theorem Sheet.nonzero_end (s : Sheet F D) (d : DisksAt F D 1)
    {γ : ℝ → ℂ} {y : ℂ} {b : ℝ} (hc : Continuous γ) (hy : y ≠ 0)
    (hi : ∀ᶠ t in 𝓝[<] b, γ t ∈ D)
    (hl : Tendsto (F ∘ γ) (𝓝[<] b) (𝓝 y)) : γ b ∈ D := by
  have hh : DisksAt F D y := by
    rcases eq_or_ne y 1 with rfl|hn
    · exact d
    exact s.regular_disks ⟨hy,hn⟩
  obtain ⟨δ,hd,hδ⟩ := hh.inner (by norm_num : (0:ℝ) < 1/64) (by norm_num)
  obtain ⟨a,ha,hm⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hi.and (hl.eventually (ball_mem_nhds _ hd)))
  have hb : a < b := ha
  have h₁ : γ '' Ioo a b ⊆ D := image_subset_iff.mpr (fun _ hx => (hm hx).1)
  have h₂ : MapsTo F (γ '' Ioo a b) (ball y δ) := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hm ht).2
  obtain ⟨g,R,hg,hD,hg'⟩ := hδ _ ((isConnected_Ioo hb).image γ hc.continuousOn) h₁ h₂
  apply (disk_shrink hg hD (le_refl _) (le_refl _) hg').1
  apply image_closure_subset_closure_image hc
  apply mem_image_of_mem
  rw [closure_Ioo hb.ne]
  exact right_mem_Icc.mpr hb.le

theorem Sheet.includes (s : Sheet F D) (d : DisksAt F D 1)
    (ho : IsOpen S) (hc : IsPreconnected S) (hz : (0:ℂ) ∈ S)
    (hg : AnalyticOnNhd ℂ g S) (he : F =ᶠ[𝓝 0] g)
    (hn : ∀ z ∈ S, g z = 0 → z ∈ D) : S ⊆ D ∧ EqOn F g S := by
  suffices hh : S ⊆ D from
    ⟨hh,(s.hol.mono hh).eqOn_of_preconnected_of_eventuallyEq hg hc hz he⟩
  intro x hx
  by_contra hb
  obtain ⟨p,hp⟩ := (ho.isConnected_iff_isPathConnected.mp ⟨⟨0,hz⟩,hc⟩).joinedIn _ hz _ hx
  let γ := p.extend
  have h0 : γ 0 = 0 := p.extend_zero
  have h1 : γ 1 = x := p.extend_one
  have hγ : Continuous γ := p.continuous_extend
  have hS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ S := by
    rw [show γ = p.extend from rfl,p.extend_apply ht]
    exact hp _
  let T := Icc (0:ℝ) 1 ∩ γ ⁻¹' Dᶜ
  have ht : (1:ℝ) ∈ T := ⟨right_mem_Icc.mpr zero_le_one,by change γ 1 ∉ D; rwa [h1]⟩
  obtain ⟨hbT,hl⟩ := (isClosed_Icc.inter (s.op.isClosed_compl.preimage hγ)).isLeast_csInf
    (show T.Nonempty from ⟨_,ht⟩) ⟨0,fun _ h => h.1.1⟩
  let b := sInf T
  have hpos : 0 < b := lt_of_le_of_ne hbT.1.1 (by
    intro he
    exact hbT.2 (show γ b ∈ D by rw [← he,h0]; exact s.inside))
  have hmem : γ b ∈ S := hS b hbT.1
  have hu : γ '' Ico 0 b ⊆ D ∩ S := by
    rintro _ ⟨t,ht,rfl⟩
    have hi : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le.trans hbT.1.2⟩
    refine ⟨?_,hS t hi⟩
    by_contra hn
    exact not_le.mpr ht.2 (hl (show t ∈ T from ⟨hi,hn⟩))
  let M := connectedComponentIn (D ∩ S) (0:ℂ)
  have hM : M ⊆ D ∩ S := connectedComponentIn_subset _ _
  have hv : γ '' Ico 0 b ⊆ M :=
    (isPreconnected_Ico.image _ hγ.continuousOn).subset_connectedComponentIn
      ⟨0,left_mem_Ico.mpr hpos,h0⟩ hu
  have hq := (s.hol.mono (hM.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono (hM.trans inter_subset_right)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn ⟨s.inside,hz⟩) he
  apply hbT.2
  refine s.nonzero_end (b := b) (y := g (γ b)) d hγ (fun h => hbT.2 (hn _ hmem h)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hpos] with t ht using
      (hu (mem_image_of_mem _ ⟨ht.1.le,ht.2⟩)).1
  apply (((hg _ hmem).continuousAt.comp hγ.continuousAt).tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht using
    (hq (hv (mem_image_of_mem _ ⟨ht.1.le,ht.2⟩))).symm

end LeanLibrary.EscapePaths
