module

public import LeanLibrary.ComplexDynamics.EscapePaths.ContainsDisk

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

/-- Only one germ in the two variables is matched, at (0,0). -/
def Matches (f : ℕ → Stage o d) (G : ℕ → ℂ × ℂ → ℂ) : Prop :=
  ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)), G p.1 p.2 = (f p.1).localAction p.2

theorem StageLimit.agreement (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r < 27/8) :
    ∀ᶠ n in atTop, EqOn (G n) (f₀ n).localAction
      (closedBall (0:ℂ) L ×ˢ closedBall (0:ℂ) r) := by
  let M := closedBall (0:ℂ) L ×ˢ closedBall (0:ℂ) r
  have hc : IsCompact M := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hd := (h.disk s d b he).1
  have hm : ∀ᶠ n in atTop, ∀ z ∈ M, AnalyticAt ℂ (G n) z ∧ AnalyticAt ℂ (f₀ n).localAction z := by
    refine on_compact (P := fun p => AnalyticAt ℂ (G p.1) p.2 ∧
      AnalyticAt ℂ (f₀ p.1).localAction p.2) hc ?_
    rintro ⟨t,z⟩ hz
    have hu := closedBall_subset_ball hr' hz.2
    exact (b.analytic t z (hd hu)).and (h.family.analytic t z hu)
  obtain ⟨_,ha,_,hb,hu⟩ := eventually_prod_iff.mp he
  filter_upwards [hm,ha] with n hn ht
  have hs : IsPreconnected M :=
    ((convex_closedBall (0:ℂ) L).prod (convex_closedBall (0:ℂ) r)).isPreconnected
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2) hs
    (show ((0:ℂ),(0:ℂ)) ∈ M from ⟨mem_closedBall_self hL,mem_closedBall_self hr⟩)
    ((eventually_mem_set.mpr hb).mono fun _ hx => hu ht hx)

theorem StageLimit.agree_near (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z), G u.1 u.2 = (f₀ u.1).localAction u.2 := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have ht := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr
    (lt_add_one ‖t‖) : t ∈ ball (0:ℂ) _)
  have hx := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hr : z ∈ ball (0:ℂ) _)
  filter_upwards [tendsto_fst.eventually (h.agreement s d b he
    (by positivity : 0 ≤ ‖t‖+1) ((norm_nonneg _).trans hr.le) hr'),
    tendsto_snd.eventually (eventually_mem_set.mpr (prod_mem_nhds ht hx))]
      with u hu hv using hu hv

end LeanLibrary.EscapePaths
