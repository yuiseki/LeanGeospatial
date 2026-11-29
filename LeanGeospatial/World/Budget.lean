import LeanGeospatial.World.Reachability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Displacement budgets and robust spatial relations

Regions `R : ι → Set X` in a metric space. `Sep c A B`: every point of `A` is
at distance at least `c` from every point of `B` (a clearance).

## Budgets

* **Per-object displacement**: if region `A` is moved by a map displacing its
  points by at most `δA` and `B` by one displacing its points by at most `δB`
  (bounds on the region's own points only, so they may depend on the state),
  the clearance drops by at most `δA + δB` (`Sep.image`).
* **Sequences of steps** with step- and object-dependent bounds `δ k i`
  (`run`): after `n` steps the remaining clearance between `i` and `j` is at
  least `c − Σ_{k<n} (δ k i + δ k j)` (`sep_run`); positive remaining clearance
  gives disjointness (`disjoint_run`). Uniform bounds give `c − 2 Σ δₖ` and
  `c − 2 n δ` (`sep_run_uniform`). No independence between steps or objects
  is assumed: the bounds are deterministic.
* **Infinite sequences**: nonnegative summable bounds with
  `Σ (δ k i + δ k j) < c` keep every finite stage disjoint
  (`disjoint_run_of_summable`).
* **Operations that cost nothing**: a common isometry keeps every clearance
  (`Sep.image_isometry`), although it may move points arbitrarily far: the
  budget is sufficient, not necessary.
* **Random bounds**: when the budget is a random variable, the probability
  of losing disjointness is at most the probability that the budget reaches
  the clearance (`violation_le`), and by Markov's inequality at most
  `E[budget] / c` (`violation_le_integral`); again no independence is needed.
  This is a high-probability statement, not an almost-sure one.

## Motion between sample times

* **Sampled collision checks are unsound**: for every time step there is a
  path free at the sample times that crosses an obstacle in between
  (`discrete_free_not_continuous`).
* **With a speed bound they become sufficient**: speed at most `v` and
  clearance more than `v h` at a sample time exclude collisions within `h` of
  it (`free_near_sample`). Dynamic feasibility of the path is not modelled.

## Robustness of relations

* **Robust containment**: if the `r`-neighbourhood of `A` lies in `B`, moving
  `A` by less than `r` keeps it in `B` (`within_of_margin`).
* **Contact is not robust**: the touching intervals `[0,1]` and `[1,2]` are
  separated by every translation of the second by `ε > 0`
  (`touch_unstable`); the disjoint intervals `(0,1)` and `(1,2)` at distance
  `0` overlap after every translation by `−ε` (`zero_clearance_unstable`).
  Externally connected and other boundary relations of RCC8 are destroyed
  by arbitrarily small perturbations; only relations with positive margin
  survive small motions.
-/

namespace Geospatial.World

open Set MeasureTheory

variable {X ι : Type*} [PseudoMetricSpace X]

/-- Clearance `c` between two sets. -/
def Sep (c : ℝ) (A B : Set X) : Prop := ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b

theorem Sep.disjoint {c : ℝ} {A B : Set X} (h : Sep c A B) (hc : 0 < c) : _root_.Disjoint A B := by
  rw [Set.disjoint_left]
  intro a ha hb
  have := h a ha a hb
  rw [dist_self] at this
  linarith

/-- **Per-object displacement costs `δA + δB` of clearance.** -/
theorem Sep.image {c δA δB : ℝ} {A B : Set X} (h : Sep c A B) {f g : X → X}
    (hf : ∀ x ∈ A, dist (f x) x ≤ δA) (hg : ∀ x ∈ B, dist (g x) x ≤ δB) :
    Sep (c - (δA + δB)) (f '' A) (g '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have h0 := h a ha b hb
  have h1 := hf a ha
  have h2 := hg b hb
  have := dist_triangle a (f a) b
  have := dist_triangle (f a) (g b) b
  rw [dist_comm] at h1
  linarith

/-- **A common isometry costs nothing.** -/
theorem Sep.image_isometry {c : ℝ} {A B : Set X} (h : Sep c A B) {f : X → X} (hf : Isometry f) :
    Sep c (f '' A) (f '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [hf.dist_eq]; exact h a ha b hb

/-- Run a sequence of per-object steps. -/
def run (F : ℕ → ι → X → X) (R : ι → Set X) : ℕ → ι → Set X
  | 0 => R
  | k + 1 => fun i => F k i '' run F R k i

/-- **Remaining clearance after `n` steps with step- and object-dependent
bounds.** -/
theorem sep_run (F : ℕ → ι → X → X) (R : ι → Set X) (δ : ℕ → ι → ℝ)
    (hδ : ∀ k i, ∀ x ∈ run F R k i, dist (F k i x) x ≤ δ k i) {c : ℝ} {i j : ι}
    (h : Sep c (R i) (R j)) (n : ℕ) :
    Sep (c - ∑ k ∈ Finset.range n, (δ k i + δ k j)) (run F R n i) (run F R n j) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_zero]; exact h
  | succ n ih =>
    have := ih.image (hδ n i) (hδ n j)
    rw [Finset.sum_range_succ, ← sub_sub]
    exact this

/-- **Disjointness while the budget lasts.** -/
theorem disjoint_run (F : ℕ → ι → X → X) (R : ι → Set X) (δ : ℕ → ι → ℝ)
    (hδ : ∀ k i, ∀ x ∈ run F R k i, dist (F k i x) x ≤ δ k i) {c : ℝ} {i j : ι}
    (h : Sep c (R i) (R j)) {n : ℕ} (hb : ∑ k ∈ Finset.range n, (δ k i + δ k j) < c) :
    _root_.Disjoint (run F R n i) (run F R n j) :=
  (sep_run F R δ hδ h n).disjoint (by linarith)

/-- **Uniform bounds**: `c − 2 Σ δₖ`, in particular `c − 2 n δ`. -/
theorem sep_run_uniform (F : ℕ → ι → X → X) (R : ι → Set X) (δ : ℕ → ℝ)
    (hδ : ∀ k i, ∀ x ∈ run F R k i, dist (F k i x) x ≤ δ k) {c : ℝ} {i j : ι}
    (h : Sep c (R i) (R j)) (n : ℕ) :
    Sep (c - 2 * ∑ k ∈ Finset.range n, δ k) (run F R n i) (run F R n j) := by
  have := sep_run F R (fun k _ => δ k) hδ h n
  simp only [← two_mul, ← Finset.mul_sum] at this
  exact this

/-- **Infinite sequences with a summable budget.** -/
theorem disjoint_run_of_summable (F : ℕ → ι → X → X) (R : ι → Set X) (δ : ℕ → ι → ℝ)
    (hδ : ∀ k i, ∀ x ∈ run F R k i, dist (F k i x) x ≤ δ k i) (hnn : ∀ k i, 0 ≤ δ k i) {c : ℝ}
    {i j : ι} (h : Sep c (R i) (R j)) (hs : Summable fun k => δ k i + δ k j)
    (hb : ∑' k, (δ k i + δ k j) < c) (n : ℕ) : _root_.Disjoint (run F R n i) (run F R n j) :=
  disjoint_run F R δ hδ h (lt_of_le_of_lt
    (hs.sum_le_tsum _ fun k _ => add_nonneg (hnn k i) (hnn k j)) hb)

/-! ## Random budgets -/

/-- Losing disjointness requires the budget to reach the clearance. -/
theorem violation_subset {Ω : Type*} (F : Ω → ℕ → ι → X → X) (R : ι → Set X)
    (δ : Ω → ℕ → ι → ℝ)
    (hδ : ∀ ω k i, ∀ x ∈ run (F ω) R k i, dist (F ω k i x) x ≤ δ ω k i) {c : ℝ} {i j : ι}
    (h : Sep c (R i) (R j)) (n : ℕ) :
    {ω | ¬ _root_.Disjoint (run (F ω) R n i) (run (F ω) R n j)} ⊆
      {ω | c ≤ ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j)} := by
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hlt
  exact hω (disjoint_run (F ω) R (δ ω) (hδ ω) h (not_le.mp hlt))

/-- **The violation probability is at most the probability that the budget
reaches the clearance.** -/
theorem violation_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℕ → ι → X → X)
    (R : ι → Set X) (δ : Ω → ℕ → ι → ℝ)
    (hδ : ∀ ω k i, ∀ x ∈ run (F ω) R k i, dist (F ω k i x) x ≤ δ ω k i) {c : ℝ} {i j : ι}
    (h : Sep c (R i) (R j)) (n : ℕ) :
    μ {ω | ¬ _root_.Disjoint (run (F ω) R n i) (run (F ω) R n j)} ≤
      μ {ω | c ≤ ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j)} :=
  measure_mono (violation_subset F R δ hδ h n)

/-- **Markov bound on the violation probability.** -/
theorem violation_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → ℕ → ι → X → X) (R : ι → Set X) (δ : Ω → ℕ → ι → ℝ)
    (hδ : ∀ ω k i, ∀ x ∈ run (F ω) R k i, dist (F ω k i x) x ≤ δ ω k i) {c : ℝ} (hc : 0 < c)
    {i j : ι} (h : Sep c (R i) (R j)) (n : ℕ)
    (hnn : 0 ≤ᵐ[μ] fun ω => ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j))
    (hint : Integrable (fun ω => ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j)) μ) :
    μ.real {ω | ¬ _root_.Disjoint (run (F ω) R n i) (run (F ω) R n j)} ≤
      (∫ ω, ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j) ∂μ) / c := by
  have hm := mul_meas_ge_le_integral_of_nonneg hnn hint c
  have hle : μ.real {ω | ¬ _root_.Disjoint (run (F ω) R n i) (run (F ω) R n j)} ≤
      μ.real {ω | c ≤ ∑ k ∈ Finset.range n, (δ ω k i + δ ω k j)} :=
    measureReal_mono (violation_subset F R δ hδ h n) (measure_ne_top _ _)
  rw [le_div_iff₀ hc, mul_comm]
  exact (mul_le_mul_of_nonneg_left hle hc.le).trans hm

/-! ## Robustness -/

/-- **Robust containment.** -/
theorem within_of_margin {A B : Set X} {r : ℝ} (hAB : Metric.thickening r A ⊆ B) {f : X → X}
    (hf : ∀ x ∈ A, dist (f x) x < r) : f '' A ⊆ B := by
  rintro _ ⟨a, ha, rfl⟩
  exact hAB (Metric.mem_thickening_iff.mpr ⟨a, ha, hf a ha⟩)

/-- **Touching is not robust**: `[0,1]` and `[1,2]` touch, every positive
translation of the second separates them. -/
theorem touch_unstable :
    (Icc (0 : ℝ) 1 ∩ Icc 1 2).Nonempty ∧
      ∀ ε > 0, _root_.Disjoint (Icc (0 : ℝ) 1) ((fun x => x + ε) '' Icc 1 2) := by
  refine ⟨⟨1, by norm_num, by norm_num⟩, fun ε hε => ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨-, hx⟩ ⟨y, ⟨hy, -⟩, rfl⟩
  linarith

/-- **Zero clearance is not robust**: `(0,1)` and `(1,2)` are disjoint, every
translation of the second by `−ε` makes them overlap. -/
theorem zero_clearance_unstable :
    _root_.Disjoint (Ioo (0 : ℝ) 1) (Ioo 1 2) ∧
      ∀ ε > 0, ε < 1 → (Ioo (0 : ℝ) 1 ∩ (fun x => x - ε) '' Ioo 1 2).Nonempty := by
  refine ⟨?_, fun ε hε hε1 => ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨hx', -⟩
    linarith
  · refine ⟨1 - ε / 2, ⟨?_, ?_⟩, 1 + ε / 2, ⟨?_, ?_⟩, ?_⟩
    all_goals linarith

/-! ## Collision checking at sample times -/

/-- **Sampled checks miss collisions**: for every time step `h > 0`, the
straight path from `−1` to `1` over `[0, h]` is free at both sample times and
passes through the obstacle `{0}` in between. -/
theorem discrete_free_not_continuous (h : ℝ) (hh : 0 < h) :
    let path : ℝ → ℝ := fun t => -1 + 2 * t / h
    path 0 ∉ ({0} : Set ℝ) ∧ path h ∉ ({0} : Set ℝ) ∧ ∃ t ∈ Ioo 0 h, path t ∈ ({0} : Set ℝ) := by
  intro path
  refine ⟨by simp [path], by simp [path, hh.ne']; norm_num, h / 2, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [path, mem_singleton_iff]
  field_simp; ring

/-- **A speed bound makes sampled checks sufficient**: if a path moves at speed
at most `v` and, at a sample time `t₀`, keeps clearance more than `v h` from the
obstacle, it avoids the obstacle during `[t₀ − h, t₀ + h]`. -/
theorem free_near_sample {p : ℝ → X} {v h r : ℝ} (hv : ∀ s t, dist (p s) (p t) ≤ v * |s - t|)
    (hvh : v * h < r) {O : Set X} {t₀ : ℝ} (hsep : Sep r {p t₀} O) {t : ℝ} (ht : |t - t₀| ≤ h)
    (hv0 : 0 ≤ v) : p t ∉ O := by
  intro hO
  have h1 := hsep (p t₀) rfl (p t) hO
  have h2 := hv t₀ t
  rw [abs_sub_comm] at h2
  have : v * |t - t₀| ≤ v * h := mul_le_mul_of_nonneg_left ht hv0
  linarith

end Geospatial.World
