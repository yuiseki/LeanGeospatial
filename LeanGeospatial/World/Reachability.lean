import LeanGeospatial.World.Scene
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clearance and reachability

* **Small motions with clearance keep regions apart** (`disjoint_image_of_clearance`):
  if every point of `A` is at distance at least `c` from every point of `B`, and
  a map moves each point by less than `c/2`, the images stay disjoint. This is
  a sufficient condition for a local deformation to preserve a `disjoint`
  constraint, complementing `deformation_breaks_disjoint`.
* **The bound `c/2` is sharp** (`clearance_sharp`): moving `0` and `1` by exactly
  `1/2` merges them.
* **Free space can be nonempty but disconnected** (`free_not_preconnected`): in
  the domain `[0, 2]` a single obstacle point `1` leaves both ends free and
  unreachable from each other. Validity of a scene does not imply that a
  goal is reachable; reachability is a separate constraint.
-/

namespace Geospatial.World

open Set

/-- **A motion smaller than half the clearance preserves disjointness.** -/
theorem disjoint_image_of_clearance {X : Type*} [PseudoMetricSpace X] {A B : Set X} {c : ℝ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b) (f : X → X) (hf : ∀ x, dist (f x) x < c / 2) :
    _root_.Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have h1 := hf a
  have h2 := hf b
  have := hc a ha b hb
  rw [hab] at h2
  have := dist_triangle a (f a) b
  rw [dist_comm] at h1
  linarith

/-- **The clearance bound is sharp.** -/
theorem clearance_sharp :
    (∀ a ∈ ({0} : Set ℝ), ∀ b ∈ ({1} : Set ℝ), 1 ≤ dist a b) ∧
      (∀ x ∈ ({0, 1} : Set ℝ), dist (1 / 2 : ℝ) x = 1 / 2) ∧
      ¬ _root_.Disjoint ((fun _ : ℝ => (1 / 2 : ℝ)) '' {0}) ((fun _ : ℝ => (1 / 2 : ℝ)) '' {1}) := by
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · rintro a rfl b rfl; norm_num [Real.dist_eq]
  · rcases hx with rfl | rfl <;> norm_num [Real.dist_eq, abs_of_pos, abs_of_neg]
  · simp

/-- **Free space can be disconnected**: `[0, 2]` minus the point `1`. -/
theorem free_not_preconnected :
    (0 : ℝ) ∈ free (Icc 0 2) (fun _ : Unit => ({1} : Set ℝ)) univ ∧
      (2 : ℝ) ∈ free (Icc 0 2) (fun _ : Unit => ({1} : Set ℝ)) univ ∧
      ¬ IsPreconnected (free (Icc (0 : ℝ) 2) (fun _ : Unit => ({1} : Set ℝ)) univ) := by
  have hmem : ∀ x : ℝ, x ∈ free (Icc 0 2) (fun _ : Unit => ({1} : Set ℝ)) univ ↔
      x ∈ Icc (0 : ℝ) 2 ∧ x ≠ 1 := by
    intro x; simp [free, occupied]
  refine ⟨(hmem 0).mpr ⟨by norm_num, by norm_num⟩, (hmem 2).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  intro h
  have ho := (isPreconnected_iff_ordConnected.mp h).out ((hmem 0).mpr ⟨by norm_num, by norm_num⟩)
    ((hmem 2).mpr ⟨by norm_num, by norm_num⟩) (show (1 : ℝ) ∈ Icc 0 2 by norm_num)
  exact ((hmem 1).mp ho).2 rfl

end Geospatial.World
