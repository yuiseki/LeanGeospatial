import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Spatial networks: embedded graphs and network length

A spatial network is a graph `G` on vertices `V` with positions
`pos : V → X` in a metric space; an edge is traversed along the straight
connection, so a walk has length the sum of the distances of its steps
(`walkLength`).

* **Network distance is at least straight-line distance**
  (`dist_le_walkLength`): every walk from `u` to `v` is at least
  `dist (pos u) (pos v)` long, so detour ratios are at least `1`.
* Reversing a walk keeps its length (`walkLength_reverse`), and lengths add
  along concatenation (`walkLength_append`).
* **A spatial network need not be connected**: the graph with no edges on
  two vertices has no walk between them (`not_reachable_bot`).

Planarity of the embedding (edges meeting only at shared endpoints) needs the
segment intersection predicates of LeanComputationalGeometry and is not
treated here.
-/

namespace Geospatial.Network

open SimpleGraph

variable {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}

/-- The length of a walk with straight edges. -/
def walkLength (pos : V → X) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => dist (pos u) (pos w) + walkLength pos p

theorem walkLength_nonneg (pos : V → X) {u v : V} (p : G.Walk u v) : 0 ≤ walkLength pos p := by
  induction p with
  | nil => simp [walkLength]
  | cons _ p ih => simp only [walkLength]; positivity

/-- **Network distance is at least straight-line distance.** -/
theorem dist_le_walkLength (pos : V → X) {u v : V} (p : G.Walk u v) :
    dist (pos u) (pos v) ≤ walkLength pos p := by
  induction p with
  | nil => simp [walkLength]
  | @cons a b c _ p ih =>
    simp only [walkLength]
    exact (dist_triangle (pos a) (pos b) (pos c)).trans (by linarith)

theorem walkLength_append (pos : V → X) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkLength pos (p.append q) = walkLength pos p + walkLength pos q := by
  induction p with
  | nil => simp [walkLength]
  | cons _ p ih => simp only [Walk.cons_append, walkLength, ih]; ring

theorem walkLength_reverse (pos : V → X) {u v : V} (p : G.Walk u v) :
    walkLength pos p.reverse = walkLength pos p := by
  induction p with
  | nil => simp [walkLength]
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, walkLength_append, ih]
    simp only [walkLength, dist_comm (pos b) (pos a), add_zero]
    ring

/-- **A spatial network need not be connected.** -/
theorem not_reachable_bot (p : (⊥ : SimpleGraph Bool).Walk false true) : False := by
  cases p with
  | cons h _ => exact h.elim

end Geospatial.Network
