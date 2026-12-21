module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletRead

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


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}


/-- Local surjectivity of the moving slices on a neighborhood that is
independent of the index and the parameter. -/
theorem RootFamily.covers (h : RootFamily a F D G) (ho : IsOpen D)
    (hf : AnalyticOnNhd ℂ F D) (hw : w ∈ D) (hd : deriv F w ≠ 0) (he : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,F w),
      ∃ v ∈ ball w ε, v ∈ D ∧ G p.1 (p.2.1,v) = p.2.2 := by
  obtain ⟨r,δ,hr,H⟩ := windows ho hf (isCompact_singleton (x := w))
    (singleton_subset_iff.mpr hw) (by simpa using hd) he
  have hp := H.pos
  have hh : 0 < δ*r/8 := by have := H.lower; positivity
  have hl := h.compact hf (isCompact_closedBall _ _) (H.fits _ (mem_singleton w)) hh
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,F w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hy : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (atTop ×ˢ 𝓝 (a,F w)) (𝓝 (F w)) :=
    continuousAt_snd.tendsto.comp tendsto_snd
  filter_upwards [ht.eventually hl,hy.eventually (closedBall_mem_nhds _ hh)] with p hn hq
  let L (_ z : ℂ) := G p.1 (p.2.1,z)-p.2.2
  obtain ⟨g,hg,_⟩ := H.solve (A := fun _ => w) (F := L) (X := univ)
    (fun _ _ => mem_singleton w) (fun _ _ z hz =>
      ((hn z hz).1.comp (f := fun z => (p.2.1,z))
        (analyticAt_const.prod analyticAt_id)).fun_sub analyticAt_const)
    (by
      intro t _ z hz
      have ha := (hn z hz).2
      rw [dist_eq_norm] at hq
      change ‖G p.1 (p.2.1,z)-p.2.2-(F z-F w)‖ ≤ _
      rw [show G p.1 (p.2.1,z)-p.2.2-(F z-F w) =
        (G p.1 (p.2.1,z)-F z)-(p.2.2-F w) by abel]
      exact (norm_sub_le _ _).trans (by linarith))
  have hs : dist (g 0) w ≤ r/2 := hg.distance _ (mem_univ _)
  exact ⟨g 0,mem_ball.mpr (by linarith),H.fits w (mem_singleton w)
    (mem_closedBall.mpr (by linarith)),sub_eq_zero.mp (hg.equation 0 (mem_univ _))⟩

end LeanLibrary.EscapePaths
