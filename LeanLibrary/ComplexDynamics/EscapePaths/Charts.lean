module

public import LeanLibrary.ComplexDynamics.EscapePaths.Dynamics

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

/-- One physical chart of a signed word. The chain after position d
is unrestricted. -/
structure Frame (d : ℕ) (R : ℝ) where
  ang : ℕ → ℚ
  domains : ℕ → Set ℂ
  roots : ℕ → ℂ
  chain : FromMain ang (domains,roots)
  signed : Signed ang d
  chart : ℂ → ℂ
  node : Node (chainPeriod ang d) (domains d) R chart
  bounds : Bounds chart R (chainPeriod ang d) d

def Frame.phase (f : Frame d R) := f.chart ∘ window [] (digitOf (f.ang d))

def Divergent (f : ℕ → Frame d R) : Prop :=
  ∀ i ≤ d, Tendsto (fun n => ((f n).ang i).den) atTop atTop

def TowerInput (d : ℕ) : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ f : ℕ → Frame d R, Divergent f →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Model (fun n => (f (φ n)).phase)

theorem bad_charts (hn : ¬ Supply d) :
    ∃ R > 0, ∃ f : ℕ → Frame d R, Divergent f ∧
      ∀ n : ℕ, ¬ Crossing (f n).phase (n+1) := by
  obtain ⟨R,hR,K,_,charts⟩ := rotation_charts
  have bad (n : ℕ) : ∃ f : Frame d R, High n f.ang d ∧ ¬ Crossing f.phase (n+1) := by
    by_contra! hh
    refine hn ⟨R,hR,n+1,by simp,max n K,?_⟩
    intro ang mH roots hc hs hq
    have hw := signed_blocks (n := d) (K := K) ang (fun i hi => hs i hi.le)
      (fun i hi => (le_max_right _ _).trans_lt (hq i hi.le))
    obtain ⟨P,hP,hb,_⟩ := charts hc d
      (fun i hi => ⟨_,[],(hw i hi).2⟩)
    exact ⟨P,hP,hb,hh ⟨ang,mH,roots,hc,hs,P,hP,hb⟩
      (fun i hi => (le_max_left _ _).trans_lt (hq i hi))⟩
  choose f hf hg using bad
  refine ⟨R,hR,f,fun i hi => tendsto_atTop_mono ?_ tendsto_id,hg⟩
  intro n
  exact le_of_lt (by exact_mod_cast hf n i hi)

theorem TowerInput.supply (h : TowerInput d) : Supply d := by
  by_contra hn
  obtain ⟨R,hR,f,hf,hb⟩ := bad_charts hn
  obtain ⟨φ,hφ,hm⟩ := h hR f hf
  obtain ⟨B,_,hc⟩ := hm.crossing
  obtain ⟨n,hs,hle⟩ := (hc.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    hφ.tendsto_atTop).eventually (eventually_ge_atTop B))).exists
  exact hb _ (crossing_mono hs (by change B ≤ (φ n:ℝ) at hle; linarith))

end LeanLibrary.EscapePaths
