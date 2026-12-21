module

public import LeanLibrary.ComplexDynamics.EscapePaths.SectorCover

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

/-- The extra +1 comes from the normalization of the strip at 1.
The orbit at time zero is the critical *value*. -/
def outValue (g : ℂ → ℂ) (w : ℂ) := g (w+1) / criticalValue

theorem outlet_add (hz : z ∈ outlet (C₀-1)) : z+1 ∈ outlet C₀ := by
  change z.re < C₀-1 at hz
  change (z+1).re < C₀
  rw [add_re,one_re]; linarith

theorem out_chart (r : Repeller F g C₀) :
    OutgoingRigidity.Chart (outValue g) (C₀-1) := by
  refine ⟨?_,?_⟩
  · intro z hz
    exact ((r.regular _ (outlet_add hz)).comp
      (f := fun z : ℂ => z+1) (analyticAt_id.fun_add analyticAt_const)).div_const
  intro z hz w hw he
  exact add_right_cancel (r.injective (outlet_add hz) (outlet_add hw)
    ((div_left_inj₀ cv_nonzero).mp he))

theorem out_abel (r : Repeller F g C₀) (hz : z ∈ outlet (C₀-1))
    (hw : z+1 ∈ outlet (C₀-1)) :
    normalizeValue F (outValue g z) = outValue g (z+1) := by
  rw [normalizeValue,outValue,mul_div_cancel₀ _ cv_nonzero,r.abel _ (outlet_add hz) (outlet_add hw)]
  rfl

theorem out_small (r : Repeller F g C₀) (hz : z ∈ outlet (C₀-1)) :
    outValue g z ≠ 0 ∧ ‖outValue g z‖ ≤ 27/10 := by
  obtain ⟨hne,hb⟩ := r.omits _ (outlet_add hz)
  refine ⟨div_ne_zero hne cv_nonzero,?_⟩
  rw [outValue,norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith

theorem trace_out (hb : Based F S) (r : Repeller F g C₀)
    (ht : OutgoingRigidity.Trace g U F OutgoingPassage.core C₀ H₀ K₀ j₀ Z₀)
    (he : EqOn b₀ (normalizeValue F) (closedBall 0 (27/10))) :
    OutSector b₀ (outValue g) (outlet (C₀-1)) (normalizedCoeff F) := by
  let v : ℂ := ⟨3/2,H₀+1⟩
  have hv : v ∈ OutgoingRigidity.sectionAt H₀ := by
    change 1 < (3:ℝ)/2 ∧ (3:ℝ)/2 < 2 ∧ H₀ < H₀+1
    norm_num
  have ha := outlet_zero hb.base r (w := Z₀ v) (by
    filter_upwards [eventually_ge_atTop j₀] with n hn
    exact (ht.returns v hv n hn).2 0 (Nat.zero_le _))
  have hg : normalizeValue F =ᶠ[𝓝 0] b₀ :=
    (eventually_mem_set.mpr (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 27/10))).mono
      (fun _ hz => (he hz).symm)
  refine outlet_sector ((normalized_drift hb).congr hg) (out_chart r)
    (fun _ hz => (out_small r hz).1) (fun _ hz hu =>
      (he (mem_closedBall_zero_iff.mpr (out_small r hz).2)).trans (out_abel r hz hu))
    (w := Z₀ v - 1) ?_
  simpa only [outValue,sub_right_comm (Z₀ v) 1,sub_add_cancel,zero_div] using
    ha.div_const criticalValue

end LeanLibrary.EscapePaths
