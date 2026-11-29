import LeanGeospatial.Region

/-!
# Spatial scenes, validity, free space, configuration obstacles and visibility

A **scene** is a family of regions `R : ι → Set M` in a space `M` (any type;
the plane, ℝ³, the sphere). Regions may overlap, contain each other or
touch: nothing requires them to be disjoint. **Validity** is satisfaction of
an explicit finite list of constraints (`Valid`), built from the relations of
`Region.lean` (`Within`, `Disjoint`, `Intersects`) and covering.

* **Invariance**: every constraint is preserved by a bijection of the space
  applied to all regions (`Constraint.holds_image`), so a common rigid motion,
  homeomorphism or any bijection keeps a valid scene valid
  (`valid_image_equiv`).
* **Local deformations need not**: a non-injective map can make disjoint
  regions intersect (`deformation_breaks_disjoint`).
* **Occupied and free space**: the union of the obstacle regions and its
  complement within a domain (`occupied`, `free`); `free_mono` (more
  obstacles, less free space).
* **Configuration obstacles for translations**: in an additive group, the
  translations `t` for which the moved robot `A + t` meets an obstacle `O` are
  exactly the Minkowski difference `O − A` (`cobs_eq_sub`). Free
  configurations are its complement. Rotations, swept volumes and dynamic
  feasibility are not modelled: a collision-free path of configurations is
  not a physically executable trajectory.
* **Visibility** in a real vector space: `q` is visible from `p` when the
  segment `[p, q]` misses the obstacles (`Visible`); symmetric
  (`visible_comm`), monotone in the obstacles (`Visible.mono`), destroyed by an
  obstacle point on the segment (`not_visible_of_mem`), and the visible region
  is star-shaped from `p` (`visible_segment`).

These are set-theoretic specifications; computing them (segment–polygon
intersection, Minkowski sums of polygons) belongs to
LeanComputationalGeometry.
-/

namespace Geospatial.World

open Set
open scoped Pointwise

variable {M ι : Type*}

/-- Constraints between regions, indexed by `ι`. -/
inductive Constraint (ι : Type*)
  | within (i j : ι)
  | disjoint (i j : ι)
  | intersects (i j : ι)
  /-- region `i` is covered by the union of the regions `js` -/
  | coveredBy (i : ι) (js : List ι)
  | nonempty (i : ι)

namespace Constraint

/-- What a constraint says about a scene. -/
def holds (R : ι → Set M) : Constraint ι → Prop
  | within i j => Within (R i) (R j)
  | disjoint i j => Disjoint (R i) (R j)
  | intersects i j => Intersects (R i) (R j)
  | coveredBy i js => R i ⊆ ⋃ j ∈ js, R j
  | nonempty i => (R i).Nonempty

/-- **Bijections preserve every constraint.** -/
theorem holds_image (f : M ≃ M) (R : ι → Set M) (c : Constraint ι) :
    c.holds (fun i => f '' R i) ↔ c.holds R := by
  cases c with
  | within i j => exact image_subset_image_iff f.injective
  | disjoint i j =>
    simp only [holds, Disjoint, ← image_inter f.injective, image_eq_empty]
  | intersects i j =>
    simp only [holds, Intersects, ← image_inter f.injective, image_nonempty]
  | coveredBy i js =>
    simp only [holds]
    rw [show (⋃ j ∈ js, f '' R j) = f '' ⋃ j ∈ js, R j by simp [image_iUnion]]
    exact image_subset_image_iff f.injective
  | nonempty i => exact image_nonempty

end Constraint

/-- A scene is valid for a list of constraints when it satisfies all of them. -/
def Valid (R : ι → Set M) (cs : List (Constraint ι)) : Prop := ∀ c ∈ cs, c.holds R

/-- **A common bijection keeps a valid scene valid.** -/
theorem valid_image_equiv (f : M ≃ M) {R : ι → Set M} {cs : List (Constraint ι)}
    (h : Valid R cs) : Valid (fun i => f '' R i) cs := fun c hc =>
  (Constraint.holds_image f R c).mpr (h c hc)

/-- Overlap is allowed: a valid scene with one region inside another
(`[0, 1] ⊆ [0, 2]` on the line) and a third touching it. -/
example : Valid (![Icc (0 : ℝ) 1, Icc 0 2, Icc 2 3])
    [.within 0 1, .intersects 1 2, .disjoint 0 2] := by
  intro c hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact Icc_subset_Icc le_rfl (by norm_num)
  · exact ⟨2, by norm_num, by norm_num⟩
  · ext x; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2; linarith

/-- **A local deformation can break disjointness**: collapsing the line onto a
point maps the disjoint regions `{0}` and `{1}` to intersecting ones. -/
theorem deformation_breaks_disjoint :
    Disjoint ({0} : Set ℝ) {1} ∧ ¬ Disjoint ((fun _ : ℝ => (0 : ℝ)) '' {0}) ((fun _ : ℝ => (0 : ℝ)) '' {1}) := by
  constructor
  · ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro h; rw [h]; norm_num
  · simp [Disjoint]

/-! ## Occupied and free space -/

/-- The space occupied by the obstacle regions `obs`. -/
def occupied (R : ι → Set M) (obs : Set ι) : Set M := ⋃ i ∈ obs, R i

/-- The free part of a domain. -/
def free (D : Set M) (R : ι → Set M) (obs : Set ι) : Set M := D \ occupied R obs

theorem free_mono (D : Set M) (R : ι → Set M) {obs obs' : Set ι} (h : obs ⊆ obs') :
    free D R obs' ⊆ free D R obs :=
  sdiff_subset_sdiff_right (biUnion_subset_biUnion_left h)

theorem disjoint_free_occupied (D : Set M) (R : ι → Set M) (obs : Set ι) :
    _root_.Disjoint (free D R obs) (occupied R obs) := disjoint_sdiff_left

/-! ## Configuration obstacles for translations -/

/-- The translations for which the moved robot `A + t` meets the obstacle `O`. -/
def cobs [AddCommGroup M] (A O : Set M) : Set M := {t | ∃ a ∈ A, a + t ∈ O}

/-- **The configuration obstacle of translations is the Minkowski difference.** -/
theorem cobs_eq_sub [AddCommGroup M] (A O : Set M) : cobs A O = O - A := by
  ext t
  simp only [cobs, mem_ofPred_eq, Set.mem_sub]
  constructor
  · rintro ⟨a, ha, hO⟩; exact ⟨a + t, hO, a, ha, by abel⟩
  · rintro ⟨o, ho, a, ha, rfl⟩; exact ⟨a, ha, by simpa using ho⟩

theorem mem_cobs_iff [AddCommGroup M] (A O : Set M) (t : M) :
    t ∈ cobs A O ↔ ((fun a => a + t) '' A ∩ O).Nonempty := by
  simp only [cobs, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_image]
  constructor
  · rintro ⟨a, ha, hO⟩; exact ⟨a + t, ⟨a, ha, rfl⟩, hO⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hO⟩; exact ⟨a, ha, hO⟩

/-! ## Visibility -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `q` is visible from `p` past the obstacle set `O`. -/
def Visible (O : Set E) (p q : E) : Prop := segment ℝ p q ∩ O = ∅

theorem visible_comm (O : Set E) (p q : E) : Visible O p q ↔ Visible O q p := by
  simp [Visible, segment_symm]

theorem Visible.mono {O O' : Set E} (h : O' ⊆ O) {p q : E} (hv : Visible O p q) : Visible O' p q :=
  subset_empty_iff.mp (hv ▸ inter_subset_inter_right _ h)

theorem not_visible_of_mem {O : Set E} {p q r : E} (hr : r ∈ segment ℝ p q) (hO : r ∈ O) :
    ¬ Visible O p q := fun h => (eq_empty_iff_forall_notMem.mp h) r ⟨hr, hO⟩

/-- **The visible region is star-shaped**: every point of a visible segment is
visible. -/
theorem visible_segment {O : Set E} {p q r : E} (hv : Visible O p q) (hr : r ∈ segment ℝ p q) :
    Visible O p r :=
  subset_empty_iff.mp (hv ▸ inter_subset_inter_left _
    ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) hr))

end Geospatial.World
