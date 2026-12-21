module

public import LeanLibrary.ComplexDynamics.SectorReflection.Involution
public import LeanLibrary.ComplexDynamics.SectorReflection.Limit
public import LeanLibrary.ComplexDynamics.SectorReflection.Slope
public import LeanLibrary.ComplexDynamics.SectorReflection.Derivative
public import LeanLibrary.ComplexDynamics.SectorReflection.Ellipse
public import LeanLibrary.ComplexDynamics.SectorReflection.Rational
public import LeanLibrary.ComplexDynamics.SectorReflection.Domain
public import LeanLibrary.ComplexDynamics.SectorReflection.Normalizer
public import LeanLibrary.ComplexDynamics.SectorReflection.Equation
public import LeanLibrary.ComplexDynamics.SectorReflection.Exponential
public import LeanLibrary.ComplexDynamics.SectorReflection.Twist
public import LeanLibrary.ComplexDynamics.SectorReflection.Quadratic

public section
noncomputable section

namespace LeanLibrary.SectorReflection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {z d : ℂ}

theorem reflected_derivative (hd : HasDerivAt f d z) :
    HasDerivAt (mirror f) (conj d) (conj z) :=
  has_mirror hd (by simpa using conj_punctured (conj z)) (slope_mirror f z)

theorem domain_invariant : MapsTo (fun z : ℂ => conj z) domainV domainV :=
  domain_conj ellipse_conj (fun z => (rational_conj z).1)

theorem mirror_analyticClass (hf : f ∈ analyticClass) : mirror f ∈ analyticClass := by
  obtain ⟨φ,hp,he⟩ := hf
  exact ⟨mirror φ,normalize_mirror hp domain_invariant (fun _ _ hd => reflected_derivative hd),
    normal_equation he domain_invariant (fun z => (rational_conj z).2.1)⟩

theorem mirror_base (hf : f ∈ baseClass) : mirror f ∈ baseClass := by
  rcases Set.mem_insert_iff.mp hf with rfl | ha
  · rw [mirror_quadratic (fun z => (rational_conj z).2.2)]
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (mirror_analyticClass ha)

theorem reflected_map (f : ℂ → ℂ) (a : ℂ) :
    mirror (twist f (turn a)) = twist (mirror f) (turn (angleMirror a)) :=
  mirror_twist f (mirror_rotation a)

end LeanLibrary.SectorReflection
