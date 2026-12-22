/-
Copyright (c) 2026 Cameron Khanpour and Samuel Talkington. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Cameron Khanpour, Samuel Talkington
-/
import PowerFlowLimits.GroundedTransfer
import PowerFlowLimits.PlanarSeparator
import PowerFlowLimits.Rayleigh
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Corollary 1(ii): planar grids through the eigenvalue bound of Spielman and Teng

The revised Corollary 1(ii) states `κ₊(B) ≥ n / (4 Δ)` for a planar grid of maximum degree `Δ`.
Its only external ingredient is Theorem 3.3 of Spielman and Teng, *Spectral partitioning works:
Planar graphs and finite element meshes*, Linear Algebra and its Applications 421 (2007): a
planar graph on `n` nodes of degree at most `Δ` has Fiedler value at most `8 Δ / n`.
`SpielmanTengPlanarFiedlerTheorem` states that bound as a theorem-valued premise, in the Rayleigh
quotient form that an eigenvector of the Fiedler value supplies. Everything from that premise to
the condition number bound is proved here.

The grid is a multigraph, and the cited theorem concerns the simple graph underneath. Merging
parallel branches does not change the susceptance matrix, so the proof works with the merged
weight `pairWeight` of each pair of buses and with its largest value in place of `b_max`.
-/

open Finset BigOperators
open Matrix
open scoped Matrix

noncomputable section

variable {n m : ℕ}

/-- Theorem 3.3 of Spielman and Teng as a theorem-valued premise. A planar graph on at least
two vertices whose degrees are at most `Δ` has a nonzero balanced vector whose Laplacian
Rayleigh quotient is at most `8 Δ / |V|`. An eigenvector of the second smallest Laplacian
eigenvalue is such a vector, so this is the statement that the Fiedler value is at most
`8 Δ / |V|`. -/
def SpielmanTengPlanarFiedlerTheorem (Planar : PlanarityPredicate) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℝ),
    2 ≤ Fintype.card V → Planar V H → (∀ v, (H.degree v : ℝ) ≤ Δ) →
      ∃ x : V → ℝ, ∑ v, x v = 0 ∧ 0 < ∑ v, x v ^ 2 ∧
        (Fintype.card V : ℝ) * (x ⬝ᵥ (H.lapMatrix ℝ *ᵥ x)) ≤ 8 * Δ * ∑ v, x v ^ 2

private theorem sum_sum_ite_pair (p q : Fin n) (hpq : p ≠ q) (w : ℝ)
    (g : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then w else 0) * g i j =
      w * g p q + w * g q p := by
  have hsplit : ∀ i j, (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then w else 0) * g i j =
      (if q = j then (if p = i then w * g i j else 0) else 0) +
        (if p = j then (if q = i then w * g i j else 0) else 0) := by
    intro i j
    by_cases h1 : p = i
    · by_cases h2 : q = j
      · have h3 : ¬p = j := fun h ↦ hpq (h.trans h2.symm)
        have h4 : ¬q = i := fun h ↦ hpq (h1.trans h.symm)
        rw [ite_eq_left (Or.inl ⟨h1, h2⟩), ite_eq_left h2, ite_eq_left h1, ite_eq_right h3,
          add_zero]
      · have h4 : ¬q = i := fun h ↦ hpq (h1.trans h.symm)
        have hcond : ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h2 h
          · exact h4 h
        rw [ite_eq_right hcond, ite_eq_right h2, zero_mul, zero_add]
        by_cases h3 : p = j
        · rw [ite_eq_left h3, ite_eq_right h4]
        · rw [ite_eq_right h3]
    · by_cases h3 : p = j
      · by_cases h4 : q = i
        · have h2 : ¬q = j := fun h ↦ hpq (h3.trans h.symm)
          rw [ite_eq_left (Or.inr ⟨h3, h4⟩), ite_eq_right h2, ite_eq_left h3, ite_eq_left h4,
            zero_add]
        · have hcond : ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact h1 h
            · exact h4 h
          rw [ite_eq_right hcond, ite_eq_left h3, ite_eq_right h4, zero_mul, add_zero]
          by_cases h2 : q = j
          · rw [ite_eq_left h2, ite_eq_right h1]
          · rw [ite_eq_right h2]
      · have hcond : ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h1 h
          · exact h3 h
        rw [ite_eq_right hcond, ite_eq_right h3, zero_mul, add_zero]
        by_cases h2 : q = j
        · rw [ite_eq_left h2, ite_eq_right h1]
        · rw [ite_eq_right h2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace WeightedGraph

/-- Total susceptance of the branches joining buses `i` and `j`, in either orientation. Merging
these parallel branches into one of this weight leaves the susceptance matrix unchanged. -/
def pairWeight (G : WeightedGraph n m) (i j : Fin n) : ℝ :=
  ∑ e, if (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
      (G.posEndpoint e = j ∧ G.negEndpoint e = i) then G.weights e else 0

theorem pairWeight_nonneg (G : WeightedGraph n m) (i j : Fin n) : 0 ≤ G.pairWeight i j := by
  unfold pairWeight
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact (G.weights_pos e).le
  · exact le_rfl

theorem pairWeight_eq_zero_of_not_adj (G : WeightedGraph n m) (i j : Fin n)
    (h : ¬G.toSimpleGraph.Adj i j) : G.pairWeight i j = 0 := by
  unfold pairWeight
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [ite_eq_right]
  intro hcond
  exact h ⟨e, hcond⟩

theorem pairWeight_self (G : WeightedGraph n m) (i : Fin n) : G.pairWeight i i = 0 :=
  G.pairWeight_eq_zero_of_not_adj i i (G.toSimpleGraph.loopless.irrefl i)

/-- `∑ᵢ ∑ⱼ W(i, j) (xᵢ - xⱼ)² = 2 xᵀ B x`, since each branch is seen from both of its ends. -/
theorem sum_pairWeight_mul_sq (G : WeightedGraph n m) (x : Fin n → ℝ) :
    ∑ i, ∑ j, G.pairWeight i j * (x i - x j) ^ 2 =
      2 * ∑ e, G.weights e * (voltageDrop G x e) ^ 2 := by
  have hswap : ∑ i, ∑ j, G.pairWeight i j * (x i - x j) ^ 2 =
      ∑ e, ∑ i, ∑ j,
        (if (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
            (G.posEndpoint e = j ∧ G.negEndpoint e = i) then G.weights e else 0) *
          (x i - x j) ^ 2 := by
    simp only [pairWeight, Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ e,
          (if (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
              (G.posEndpoint e = j ∧ G.negEndpoint e = i) then G.weights e else 0) *
            (x i - x j) ^ 2
        = ∑ i, ∑ e, ∑ j,
          (if (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
              (G.posEndpoint e = j ∧ G.negEndpoint e = i) then G.weights e else 0) *
            (x i - x j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ e, ∑ i, ∑ j,
          (if (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
              (G.posEndpoint e = j ∧ G.negEndpoint e = i) then G.weights e else 0) *
            (x i - x j) ^ 2 := Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum_sum_ite_pair _ _ (G.endpoints_ne e), voltageDrop_eq_endpoint_diff]
  ring

/-- The merged weight of a pair of buses is at most the weighted degree of its first bus. -/
theorem pairWeight_le_weightedDegree_left (G : WeightedGraph n m) (i j : Fin n) :
    G.pairWeight i j ≤ G.weightedDegree i := by
  unfold pairWeight weightedDegree incidentEdges
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hcond : (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
      (G.posEndpoint e = j ∧ G.negEndpoint e = i)
  · have hinc : i = G.posEndpoint e ∨ i = G.negEndpoint e := by
      rcases hcond with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact Or.inl hp.symm
      · exact Or.inr hq.symm
    rw [ite_eq_left hcond, ite_eq_left hinc]
  · rw [ite_eq_right hcond]
    split_ifs
    · exact (G.weights_pos e).le
    · exact le_rfl

/-- The merged weight of a pair of buses is at most the weighted degree of its second bus. -/
theorem pairWeight_le_weightedDegree_right (G : WeightedGraph n m) (i j : Fin n) :
    G.pairWeight i j ≤ G.weightedDegree j := by
  unfold pairWeight weightedDegree incidentEdges
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hcond : (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
      (G.posEndpoint e = j ∧ G.negEndpoint e = i)
  · have hinc : j = G.posEndpoint e ∨ j = G.negEndpoint e := by
      rcases hcond with ⟨_, hq⟩ | ⟨hp, _⟩
      · exact Or.inr hq.symm
      · exact Or.inl hp.symm
    rw [ite_eq_left hcond, ite_eq_left hinc]
  · rw [ite_eq_right hcond]
    split_ifs
    · exact (G.weights_pos e).le
    · exact le_rfl

/-- Lemma 1(i) for merged parallel branches: `λ_max(B) ≥ 2 W(i, j)` for distinct buses.
Test vector: `eᵢ - eⱼ`. -/
theorem two_mul_pairWeight_le_lambdaMax (G : WeightedGraph n m) (i j : Fin n)
    (hij : i ≠ j) :
    2 * G.pairWeight i j ≤ laplacianEigenvalueMax G (fun _ ↦ 1) := by
  set x : Fin n → ℝ := fun v ↦ if v = i then 1 else if v = j then -1 else 0 with hx_def
  have hx_i : x i = 1 := by simp [hx_def]
  have hx_j : x j = -1 := by simp [hx_def, hij.symm]
  have hx_sq : ∑ v, x v ^ 2 = 2 := by
    have hpt : ∀ v, x v ^ 2 =
        (if v = i then (1 : ℝ) else 0) + (if v = j then (1 : ℝ) else 0) := by
      intro v
      by_cases h1 : v = i
      · simp [hx_def, h1, hij]
      · by_cases h2 : v = j
        · simp [hx_def, h2, hij.symm]
        · simp [hx_def, h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', Finset.mem_univ]
    norm_num
  have h_comm : ∑ v, (∑ w, G.laplacian (fun _ ↦ 1) v w * x w) * x v =
      ∑ v, x v * ∑ w, G.laplacian (fun _ ↦ 1) v w * x w := by
    apply Finset.sum_congr rfl
    intro v _
    ring
  have h_lower : 4 * G.pairWeight i j ≤
      ∑ v, (∑ w, G.laplacian (fun _ ↦ 1) v w * x w) * x v := by
    rw [h_comm, laplacian_quadratic]
    unfold pairWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hcond : (G.posEndpoint e = i ∧ G.negEndpoint e = j) ∨
        (G.posEndpoint e = j ∧ G.negEndpoint e = i)
    · rw [ite_eq_left hcond, voltageDrop_eq_endpoint_diff]
      rcases hcond with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hp, hq, hx_i, hx_j]
        have h4 : ((1 : ℝ) - -1) ^ 2 = 4 := by norm_num
        rw [h4]
        linarith
      · rw [hp, hq, hx_i, hx_j]
        have h4 : ((-1 : ℝ) - 1) ^ 2 = 4 := by norm_num
        rw [h4]
        linarith
    · rw [ite_eq_right hcond, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (G.weights_pos e).le) (sq_nonneg _)
  have h2 := rayleigh_div_le_lambdaMax G (fun _ ↦ 1) x (by rw [hx_sq]; norm_num)
  rw [hx_sq] at h2
  linarith

/-- The degree in the underlying simple graph is at most the number of incident branches. -/
theorem degree_toSimpleGraph_le (G : WeightedGraph n m) [DecidableRel G.toSimpleGraph.Adj]
    (v : Fin n) : G.toSimpleGraph.degree v ≤ (G.incidentEdges v).card := by
  classical
  have hsub : G.toSimpleGraph.neighborFinset v ⊆
      (G.incidentEdges v).image
        (fun e ↦ if G.posEndpoint e = v then G.negEndpoint e else G.posEndpoint e) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    obtain ⟨e, he⟩ := hu
    rw [Finset.mem_image]
    refine ⟨e, ?_, ?_⟩
    · simp only [WeightedGraph.incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact Or.inl hp.symm
      · exact Or.inr hq.symm
    · rcases he with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [ite_eq_left hp, hq]
      · have hne : G.posEndpoint e ≠ v := by
          intro h
          exact G.endpoints_ne e (h.trans hq.symm)
        rw [ite_eq_right hne, hp]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end WeightedGraph

/-- The spectral core of Corollary 1(ii). Relative to the theorem of Spielman and Teng, a planar
grid has a pair of distinct buses of largest merged weight `W` with `λ₂(B) n ≤ 8 Δ W`. -/
theorem exists_heaviestPair_lambda2_mul_card_le (Planar : PlanarityPredicate)
    (hST : SpielmanTengPlanarFiedlerTheorem Planar) (G : WeightedGraph n m)
    (hplanar : Planar _ G.toSimpleGraph) (hn : 2 ≤ n) (Δ : ℝ)
    (hdegree : ∀ i, ((G.incidentEdges i).card : ℝ) ≤ Δ) :
    ∃ i j : Fin n, i ≠ j ∧
      laplacian_eigenvalue₂ G (fun _ ↦ 1) * n ≤ 8 * Δ * G.pairWeight i j := by
  classical
  -- a pair of distinct buses of largest merged weight
  let offDiagonal : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hoff_nonempty : offDiagonal.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp only [offDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨q, hq_mem, hq_max⟩ := Finset.exists_max_image offDiagonal
    (fun q ↦ G.pairWeight q.1 q.2) hoff_nonempty
  have hq_ne : q.1 ≠ q.2 := by
    simpa [offDiagonal] using hq_mem
  have hmax : ∀ a b, G.pairWeight a b ≤ G.pairWeight q.1 q.2 := by
    intro a b
    by_cases hab : a = b
    · rw [hab, G.pairWeight_self]
      exact G.pairWeight_nonneg _ _
    · exact hq_max (a, b) (by simp [offDiagonal, hab])
  refine ⟨q.1, q.2, hq_ne, ?_⟩
  -- the test vector of the cited theorem
  have hdeg_simple : ∀ v, (G.toSimpleGraph.degree v : ℝ) ≤ Δ := by
    intro v
    exact le_trans (by exact_mod_cast G.degree_toSimpleGraph_le v) (hdegree v)
  obtain ⟨x, hx_sum, hx_pos, hx_bound⟩ :=
    hST (Fin n) G.toSimpleGraph Δ (by simpa using hn) hplanar hdeg_simple
  rw [Fintype.card_fin] at hx_bound
  have hquad : x ⬝ᵥ (G.toSimpleGraph.lapMatrix ℝ *ᵥ x) =
      (∑ i, ∑ j, if G.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
    rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
  have hW_nonneg := G.pairWeight_nonneg q.1 q.2
  have henergy : 2 * ∑ e, G.weights e * (voltageDrop G x e) ^ 2 ≤
      G.pairWeight q.1 q.2 *
        ∑ i, ∑ j, if G.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0 := by
    rw [← G.sum_pairWeight_mul_sq x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hadj : G.toSimpleGraph.Adj i j
    · rw [ite_eq_left hadj]
      exact mul_le_mul_of_nonneg_right (hmax i j) (sq_nonneg _)
    · rw [ite_eq_right hadj, G.pairWeight_eq_zero_of_not_adj i j hadj, zero_mul, mul_zero]
  have hray := lambda2_mul_sq_le_energy_of_balanced G x hx_sum
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hchain : laplacian_eigenvalue₂ G (fun _ ↦ 1) * n * ∑ v, x v ^ 2 ≤
      8 * Δ * G.pairWeight q.1 q.2 * ∑ v, x v ^ 2 := by
    calc laplacian_eigenvalue₂ G (fun _ ↦ 1) * n * ∑ v, x v ^ 2
        = n * (laplacian_eigenvalue₂ G (fun _ ↦ 1) * ∑ v, x v ^ 2) := by ring
      _ ≤ n * ∑ e, G.weights e * (voltageDrop G x e) ^ 2 :=
          mul_le_mul_of_nonneg_left hray hn_nonneg
      _ = n / 2 * (2 * ∑ e, G.weights e * (voltageDrop G x e) ^ 2) := by ring
      _ ≤ n / 2 * (G.pairWeight q.1 q.2 *
            ∑ i, ∑ j, if G.toSimpleGraph.Adj i j then (x i - x j) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left henergy (div_nonneg hn_nonneg (by norm_num))
      _ = G.pairWeight q.1 q.2 * (n * (x ⬝ᵥ (G.toSimpleGraph.lapMatrix ℝ *ᵥ x))) := by
          rw [hquad]
          ring
      _ ≤ G.pairWeight q.1 q.2 * (8 * Δ * ∑ v, x v ^ 2) :=
          mul_le_mul_of_nonneg_left hx_bound hW_nonneg
      _ = 8 * Δ * G.pairWeight q.1 q.2 * ∑ v, x v ^ 2 := by ring
  exact le_of_mul_le_mul_right hchain hx_pos

/-- Corollary 1(ii): a planar grid of maximum degree `Δ` has `κ₊(B) ≥ n / (4 Δ)` for every
positive choice of susceptances, relative to the theorem of Spielman and Teng. -/
theorem planar_kappa_bound_from_spielman_teng (Planar : PlanarityPredicate)
    (hST : SpielmanTengPlanarFiedlerTheorem Planar) (G : WeightedGraph n m)
    (hplanar : Planar _ G.toSimpleGraph) (hn : 2 ≤ n) (Δ : ℝ)
    (hdegree : ∀ i, ((G.incidentEdges i).card : ℝ) ≤ Δ)
    (hconn : G.CombinatoriallyConnected) :
    (n : ℝ) / (4 * Δ) ≤ effectiveConditionNumber G (fun _ ↦ 1) := by
  obtain ⟨i, j, hij, hbound⟩ :=
    exists_heaviestPair_lambda2_mul_card_le Planar hST G hplanar hn Δ hdegree
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlambda := combinatoriallyConnected_implies_spectralConnected G hconn (by omega)
  unfold WeightedGraph.Connected at hlambda
  have hW_nonneg := G.pairWeight_nonneg i j
  have hlmax := G.two_mul_pairWeight_le_lambdaMax i j hij
  have hΔ_pos : 0 < Δ := by
    by_contra hΔ
    have hnonpos : 8 * Δ * G.pairWeight i j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hΔ]) hW_nonneg
    linarith [mul_pos hlambda hn_pos]
  unfold effectiveConditionNumber
  rw [div_le_div_iff₀ (by linarith) hlambda]
  calc (n : ℝ) * laplacian_eigenvalue₂ G (fun _ ↦ 1)
      = laplacian_eigenvalue₂ G (fun _ ↦ 1) * n := by ring
    _ ≤ 8 * Δ * G.pairWeight i j := hbound
    _ = 2 * G.pairWeight i j * (4 * Δ) := by ring
    _ ≤ laplacianEigenvalueMax G (fun _ ↦ 1) * (4 * Δ) :=
        mul_le_mul_of_nonneg_right hlmax (by linarith)

/-- Corollary 1(ii) for the grounded matrix with half the constant: `κ₂(B_r) ≥ n / (8 Δ)`. -/
theorem grounded_planar_kappa_bound_from_spielman_teng (Planar : PlanarityPredicate)
    (hST : SpielmanTengPlanarFiedlerTheorem Planar) (G : WeightedGraph n m) (r : Fin n)
    (hplanar : Planar _ G.toSimpleGraph) (hn : 2 ≤ n) (Δ : ℝ)
    (hdegree : ∀ i, ((G.incidentEdges i).card : ℝ) ≤ Δ)
    (hconn : G.CombinatoriallyConnected) :
    (n : ℝ) / (8 * Δ) ≤ groundedConditionNumber G r := by
  obtain ⟨i, j, hij, hbound⟩ :=
    exists_heaviestPair_lambda2_mul_card_le Planar hST G hplanar hn Δ hdegree
  have hn2 : 1 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlambda := combinatoriallyConnected_implies_spectralConnected G hconn hn2
  unfold WeightedGraph.Connected at hlambda
  have hW_nonneg := G.pairWeight_nonneg i j
  have hΔ_pos : 0 < Δ := by
    by_contra hΔ
    have hnonpos : 8 * Δ * G.pairWeight i j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hΔ]) hW_nonneg
    linarith [mul_pos hlambda hn_pos]
  have hW_pos : 0 < G.pairWeight i j := by
    by_contra hW
    have hzero : G.pairWeight i j = 0 := le_antisymm (not_lt.mp hW) hW_nonneg
    rw [hzero, mul_zero] at hbound
    linarith [mul_pos hlambda hn_pos]
  -- a retained end of the heaviest pair carries its weight on the diagonal of `B_r`
  have hq : G.pairWeight i j ≤ groundedLaplacianEigenvalueMax G r := by
    by_cases hi : i = r
    · have hj : j ≠ r := fun h ↦ hij (hi.trans h.symm)
      let k : GroundedIndex r := ⟨j, hj⟩
      calc G.pairWeight i j ≤ G.weightedDegree k := G.pairWeight_le_weightedDegree_right i j
        _ = groundedLaplacian G r k k := by
          rw [groundedLaplacian_apply, weightedDegree_eq_diag]
        _ ≤ groundedLaplacianEigenvalueMax G r := grounded_diag_le_eigenvalueMax G r k
    · let k : GroundedIndex r := ⟨i, hi⟩
      calc G.pairWeight i j ≤ G.weightedDegree k := G.pairWeight_le_weightedDegree_left i j
        _ = groundedLaplacian G r k k := by
          rw [groundedLaplacian_apply, weightedDegree_eq_diag]
        _ ≤ groundedLaplacianEigenvalueMax G r := grounded_diag_le_eigenvalueMax G r k
  have htransfer := groundedConditionNumber_ge_of_lambda2_mul_le G r hconn hn2 n
    (8 * Δ * G.pairWeight i j) (G.pairWeight i j) hn_pos hW_nonneg hq hbound
  have hsimp : (n : ℝ) * G.pairWeight i j / (8 * Δ * G.pairWeight i j) = n / (8 * Δ) := by
    field_simp
  rwa [hsimp] at htransfer

end
