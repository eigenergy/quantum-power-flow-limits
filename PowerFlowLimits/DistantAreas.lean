/-
Copyright (c) 2026 Cameron Khanpour and Samuel Talkington. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Cameron Khanpour, Samuel Talkington
-/
import PowerFlowLimits.AnyDistribution
import PowerFlowLimits.GroundedTransfer
import PowerFlowLimits.Rayleigh
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Proposition 1 (prop:corridor) for two distant areas

The revised Proposition 1 takes two bus sets `V_S` and `V_T` of at least `β n` buses each at hop
distance `d`, and the set `E_C` of branches that do not lie inside one of them. It proves
`κ₊(B) ≥ β d² max{b(E), n b_max} / b(E_C) ≥ β d² n / |E_C|`.

The proof uses the potential `x_v = -1 + 2 min(dist(v, V_S), d) / d`. Only two properties of the
distance are needed: it changes by at most one along a branch, it vanishes on `V_S`, and it is at
least `d` on `V_T`. `DistantAreas` records a function with these properties, which is a
certificate that the hop distance is at least `d`. The certificate is built from the graph
distance in `exists_distantAreas_of_dist`, and from the path of the corridor of the submitted
letter in `CorridorTopology.distantAreas`, which recovers that case with the constant `β` in place
of `2 β²`.
-/

open Finset BigOperators

noncomputable section

variable {n m : ℕ}

/-- The level potential `-1 + 2 min(level, d) / d`. -/
def levelPotential (level : Fin n → ℕ) (d : ℕ) (v : Fin n) : ℝ :=
  -1 + 2 * ((min (level v) d : ℕ) : ℝ) / d

theorem levelPotential_of_level_eq_zero (level : Fin n → ℕ) (d : ℕ) (v : Fin n)
    (h : level v = 0) : levelPotential level d v = -1 := by
  simp [levelPotential, h]

theorem levelPotential_of_le_level (level : Fin n → ℕ) (d : ℕ) (v : Fin n)
    (hd : 0 < d) (h : d ≤ level v) : levelPotential level d v = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold levelPotential
  rw [min_eq_right h, mul_div_assoc, div_self hd_ne]
  norm_num

theorem levelPotential_eq_of_clamp_eq (level : Fin n → ℕ) (d : ℕ) (u w : Fin n)
    (h : min (level u) d = min (level w) d) :
    levelPotential level d u = levelPotential level d w := by
  simp only [levelPotential, h]

private theorem clamp_sub_sq_le_one (a b d : ℕ) (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) :
    (((min a d : ℕ) : ℝ) - ((min b d : ℕ) : ℝ)) ^ 2 ≤ 1 := by
  have h3 : min a d ≤ min b d + 1 := by
    rcases min_choice b d with hb | hb
    · rw [hb]
      exact (min_le_left a d).trans h1
    · rw [hb]
      exact (min_le_right a d).trans (Nat.le_succ d)
  have h4 : min b d ≤ min a d + 1 := by
    rcases min_choice a d with ha | ha
    · rw [ha]
      exact (min_le_left b d).trans h2
    · rw [ha]
      exact (min_le_right b d).trans (Nat.le_succ d)
  have h3' : ((min a d : ℕ) : ℝ) ≤ ((min b d : ℕ) : ℝ) + 1 := by exact_mod_cast h3
  have h4' : ((min b d : ℕ) : ℝ) ≤ ((min a d : ℕ) : ℝ) + 1 := by exact_mod_cast h4
  nlinarith [mul_nonneg (sub_nonneg.mpr h3') (sub_nonneg.mpr h4')]

/-- Along a branch whose two levels differ by at most one, the potential changes by at most
`2 / d`. -/
theorem levelPotential_sub_sq_le (level : Fin n → ℕ) (d : ℕ) (u w : Fin n)
    (h1 : level u ≤ level w + 1) (h2 : level w ≤ level u + 1) :
    (levelPotential level d u - levelPotential level d w) ^ 2 ≤ 4 / (d : ℝ) ^ 2 := by
  have hclamp := clamp_sub_sq_le_one (level u) (level w) d h1 h2
  have hrewrite : (levelPotential level d u - levelPotential level d w) ^ 2 =
      4 * (((min (level u) d : ℕ) : ℝ) - ((min (level w) d : ℕ) : ℝ)) ^ 2 / (d : ℝ) ^ 2 := by
    simp only [levelPotential]
    ring
  rw [hrewrite]
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) hd2

/-- A certificate that two bus sets are at hop distance at least `d`, together with the set of
branches on which the level potential may change. The function `level` vanishes on the first
set, is at least `d` on the second, and changes by at most one along every branch. The distance
to the first set is such a function, and every such function is a lower bound on that distance. -/
structure DistantAreas (G : WeightedGraph n m) (VS VT : Finset (Fin n)) (d : ℕ)
    (EC : Finset (Fin m)) where
  /-- A lower bound on the hop distance to the first set. -/
  level : Fin n → ℕ
  distance_pos : 0 < d
  left_level : ∀ v ∈ VS, level v = 0
  right_level : ∀ v ∈ VT, d ≤ level v
  step : ∀ e, level (G.posEndpoint e) ≤ level (G.negEndpoint e) + 1 ∧
    level (G.negEndpoint e) ≤ level (G.posEndpoint e) + 1
  flat : ∀ e ∉ EC, min (level (G.posEndpoint e)) d = min (level (G.negEndpoint e)) d

namespace DistantAreas

variable {G : WeightedGraph n m} {VS VT : Finset (Fin n)} {d : ℕ} {EC : Finset (Fin m)}

/-- The certificate depends on the incidence structure only, so it survives a change of
weights. -/
def withWeights (A : DistantAreas G VS VT d EC) (w : Fin m → ℝ) (hw : ∀ e, 0 < w e) :
    DistantAreas (G.withWeights w hw) VS VT d EC where
  level := A.level
  distance_pos := A.distance_pos
  left_level := A.left_level
  right_level := A.right_level
  step := A.step
  flat := A.flat

theorem disjoint (A : DistantAreas G VS VT d EC) : Disjoint VS VT := by
  rw [Finset.disjoint_left]
  intro v hS hT
  have h0 := A.left_level v hS
  have hd := A.right_level v hT
  have hpos := A.distance_pos
  omega

/-- Two disjoint sets of at least `β n > 0` buses force at least two buses. -/
theorem one_lt_card (A : DistantAreas G VS VT d EC) (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) : 1 < n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hβn_pos : 0 < β * n := mul_pos hβ hn_pos
  have hS : 0 < VS.card := by exact_mod_cast lt_of_lt_of_le hβn_pos hVS_size
  have hT : 0 < VT.card := by exact_mod_cast lt_of_lt_of_le hβn_pos hVT_size
  have hunion := Finset.card_union_of_disjoint A.disjoint
  have hle : (VS ∪ VT).card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ (VS ∪ VT))
  omega

/-- The Rayleigh quotient of the level potential bounds the second Laplacian eigenvalue:
`λ₂ β n d² ≤ 2 b(E_C)`. -/
theorem lambda2_mul_le (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) :
    laplacian_eigenvalue₂ G (fun _ ↦ 1) * (β * n * (d : ℝ) ^ 2) ≤
      2 * ∑ e ∈ EC, G.weights e := by
  have hsum_nonneg : 0 ≤ ∑ e ∈ EC, G.weights e :=
    Finset.sum_nonneg fun e _ ↦ (G.weights_pos e).le
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hcast : (n : ℝ) = 0 := by exact_mod_cast hn0
    rw [hcast, mul_zero, zero_mul, mul_zero]
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast A.distance_pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hβn_pos : 0 < β * n := mul_pos hβ hn_pos
  have hST : Disjoint VS VT := A.disjoint
  have hx_VS : ∀ v ∈ VS, levelPotential A.level d v = -1 := fun v hv ↦
    levelPotential_of_level_eq_zero A.level d v (A.left_level v hv)
  have hx_VT : ∀ v ∈ VT, levelPotential A.level d v = 1 := fun v hv ↦
    levelPotential_of_le_level A.level d v A.distance_pos (A.right_level v hv)
  -- only the branches of `EC` contribute, each at most `4 b_e / d²`
  have henergy : ∑ e, G.weights e * (voltageDrop G (levelPotential A.level d) e) ^ 2 ≤
      4 / (d : ℝ) ^ 2 * ∑ e ∈ EC, G.weights e := by
    calc ∑ e, G.weights e * (voltageDrop G (levelPotential A.level d) e) ^ 2
        ≤ ∑ e, if e ∈ EC then G.weights e * (4 / (d : ℝ) ^ 2) else 0 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [voltageDrop_eq_endpoint_diff]
          by_cases he : e ∈ EC
          · rw [ite_eq_left he]
            exact mul_le_mul_of_nonneg_left
              (levelPotential_sub_sq_le A.level d _ _ (A.step e).1 (A.step e).2)
              (G.weights_pos e).le
          · have hflat := levelPotential_eq_of_clamp_eq A.level d _ _ (A.flat e he)
            rw [ite_eq_right he, hflat, sub_self]
            simp
      _ = ∑ e ∈ EC, G.weights e * (4 / (d : ℝ) ^ 2) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = 4 / (d : ℝ) ^ 2 * ∑ e ∈ EC, G.weights e := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
  -- the centred potential keeps squared norm at least `2 β n`
  have hnorm : 2 * β * n ≤ ∑ v, proj (levelPotential A.level d) v ^ 2 := by
    set c : ℝ := (∑ w, levelPotential A.level d w) / n with hc_def
    have hy_v : ∀ v, proj (levelPotential A.level d) v = levelPotential A.level d v - c :=
      fun v ↦ rfl
    have hy_VS : ∀ v ∈ VS, proj (levelPotential A.level d) v = -1 - c := by
      intro v hv
      rw [hy_v, hx_VS v hv]
    have hy_VT : ∀ v ∈ VT, proj (levelPotential A.level d) v = 1 - c := by
      intro v hv
      rw [hy_v, hx_VT v hv]
    set a : ℝ := (VS.card : ℝ) with ha_def
    set b : ℝ := (VT.card : ℝ) with hb_def
    have ha_pos : 0 < a := lt_of_lt_of_le hβn_pos hVS_size
    have hb_pos : 0 < b := lt_of_lt_of_le hβn_pos hVT_size
    have hsub : ∑ v ∈ VS ∪ VT, proj (levelPotential A.level d) v ^ 2 ≤
        ∑ v, proj (levelPotential A.level d) v ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ ↦ sq_nonneg _
    have hsplit : ∑ v ∈ VS ∪ VT, proj (levelPotential A.level d) v ^ 2 =
        a * (-1 - c) ^ 2 + b * (1 - c) ^ 2 := by
      rw [Finset.sum_union hST]
      congr 1
      · rw [Finset.sum_congr rfl fun v hv ↦ by rw [hy_VS v hv],
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl fun v hv ↦ by rw [hy_VT v hv],
          Finset.sum_const, nsmul_eq_mul]
    have hid : (a + b) * (a * (-1 - c) ^ 2 + b * (1 - c) ^ 2) =
        ((a + b) * c + (a - b)) ^ 2 + 4 * (a * b) := by ring
    have h1 : β * n * b ≤ a * b := mul_le_mul_of_nonneg_right hVS_size hb_pos.le
    have h2 : a * (β * n) ≤ a * b := mul_le_mul_of_nonneg_left hVT_size ha_pos.le
    have hchain : (a + b) * (2 * β * n) ≤
        (a + b) * (a * (-1 - c) ^ 2 + b * (1 - c) ^ 2) := by
      rw [hid]
      nlinarith [sq_nonneg ((a + b) * c + (a - b))]
    have hab_pos : 0 < a + b := by linarith
    have hmin := le_of_mul_le_mul_left hchain hab_pos
    calc 2 * β * n ≤ a * (-1 - c) ^ 2 + b * (1 - c) ^ 2 := hmin
      _ = ∑ v ∈ VS ∪ VT, proj (levelPotential A.level d) v ^ 2 := hsplit.symm
      _ ≤ ∑ v, proj (levelPotential A.level d) v ^ 2 := hsub
  have hray := lambda2_mul_proj_sq_le_energy G (levelPotential A.level d) hn
  by_cases hl : 0 ≤ laplacian_eigenvalue₂ G (fun _ ↦ 1)
  · have h1 : laplacian_eigenvalue₂ G (fun _ ↦ 1) * (2 * β * n) ≤
        4 / (d : ℝ) ^ 2 * ∑ e ∈ EC, G.weights e :=
      (mul_le_mul_of_nonneg_left hnorm hl).trans (hray.trans henergy)
    have hd2_ne : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    have h2 : 4 / (d : ℝ) ^ 2 * (∑ e ∈ EC, G.weights e) * ((d : ℝ) ^ 2 / 2) =
        2 * ∑ e ∈ EC, G.weights e := by
      rw [show 4 / (d : ℝ) ^ 2 * (∑ e ∈ EC, G.weights e) * ((d : ℝ) ^ 2 / 2) =
        2 * (∑ e ∈ EC, G.weights e) * ((d : ℝ) ^ 2 / (d : ℝ) ^ 2) by ring, div_self hd2_ne,
        mul_one]
    calc laplacian_eigenvalue₂ G (fun _ ↦ 1) * (β * n * (d : ℝ) ^ 2)
        = laplacian_eigenvalue₂ G (fun _ ↦ 1) * (2 * β * n) * ((d : ℝ) ^ 2 / 2) := by ring
      _ ≤ 4 / (d : ℝ) ^ 2 * (∑ e ∈ EC, G.weights e) * ((d : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg _) (by norm_num))
      _ = 2 * ∑ e ∈ EC, G.weights e := h2
  · have hneg : laplacian_eigenvalue₂ G (fun _ ↦ 1) * (β * n * (d : ℝ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl)
        (mul_nonneg hβn_pos.le (sq_nonneg _))
    linarith

/-- The branches between the two areas carry positive weight on a connected grid. -/
theorem corridorWeight_pos (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (hconn : G.CombinatoriallyConnected) :
    0 < ∑ e ∈ EC, G.weights e := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hn2 := A.one_lt_card hn β hβ hVS_size hVT_size
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast A.distance_pos
  have hlambda := combinatoriallyConnected_implies_spectralConnected G hconn hn2
  unfold WeightedGraph.Connected at hlambda
  have hbound := A.lambda2_mul_le β hβ hVS_size hVT_size
  have hfactor : 0 < β * n * (d : ℝ) ^ 2 := mul_pos (mul_pos hβ hn_pos) (pow_pos hd_pos 2)
  nlinarith [mul_pos hlambda hfactor]

/-- Proposition 1, total weight term: `κ₊(B) ≥ β d² b(E) / b(E_C)`. -/
theorem kappa_bound_totalWeight (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (hconn : G.CombinatoriallyConnected) :
    β * (d : ℝ) ^ 2 * G.totalWeight / (∑ e ∈ EC, G.weights e) ≤
      effectiveConditionNumber G (fun _ ↦ 1) := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hn2 := A.one_lt_card hn β hβ hVS_size hVT_size
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlambda := combinatoriallyConnected_implies_spectralConnected G hconn hn2
  unfold WeightedGraph.Connected at hlambda
  have hbound := A.lambda2_mul_le β hβ hVS_size hVT_size
  have hsum_pos := A.corridorWeight_pos β hβ hVS_size hVT_size hconn
  have hlmax := two_totalWeight_div_card_le_lambdaMax G hn
  have hW_nn : 0 ≤ G.totalWeight :=
    Finset.sum_nonneg fun e _ ↦ (G.weights_pos e).le
  unfold effectiveConditionNumber
  rw [div_le_div_iff₀ hsum_pos hlambda]
  calc β * (d : ℝ) ^ 2 * G.totalWeight * laplacian_eigenvalue₂ G (fun _ ↦ 1)
      = (G.totalWeight / n) *
          (laplacian_eigenvalue₂ G (fun _ ↦ 1) * (β * n * (d : ℝ) ^ 2)) := by
        field_simp
    _ ≤ (G.totalWeight / n) * (2 * ∑ e ∈ EC, G.weights e) :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg hW_nn hn_pos.le)
    _ = (2 * G.totalWeight / n) * (∑ e ∈ EC, G.weights e) := by ring
    _ ≤ laplacianEigenvalueMax G (fun _ ↦ 1) * (∑ e ∈ EC, G.weights e) :=
        mul_le_mul_of_nonneg_right hlmax hsum_pos.le

/-- Proposition 1, single branch term: `κ₊(B) ≥ β d² n b_e / b(E_C)` for every branch `e`. -/
theorem kappa_bound_edge (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) (e : Fin m)
    (hconn : G.CombinatoriallyConnected) :
    β * (d : ℝ) ^ 2 * ((n : ℝ) * G.weights e) / (∑ e ∈ EC, G.weights e) ≤
      effectiveConditionNumber G (fun _ ↦ 1) := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hn2 := A.one_lt_card hn β hβ hVS_size hVT_size
  have hlambda := combinatoriallyConnected_implies_spectralConnected G hconn hn2
  unfold WeightedGraph.Connected at hlambda
  have hbound := A.lambda2_mul_le β hβ hVS_size hVT_size
  have hsum_pos := A.corridorWeight_pos β hβ hVS_size hVT_size hconn
  unfold effectiveConditionNumber
  rw [div_le_div_iff₀ hsum_pos hlambda]
  calc β * (d : ℝ) ^ 2 * ((n : ℝ) * G.weights e) * laplacian_eigenvalue₂ G (fun _ ↦ 1)
      = G.weights e * (laplacian_eigenvalue₂ G (fun _ ↦ 1) * (β * n * (d : ℝ) ^ 2)) := by
        ring
    _ ≤ G.weights e * (2 * ∑ e ∈ EC, G.weights e) :=
        mul_le_mul_of_nonneg_left hbound (G.weights_pos e).le
    _ = (2 * G.weights e) * (∑ e ∈ EC, G.weights e) := by ring
    _ ≤ laplacianEigenvalueMax G (fun _ ↦ 1) * (∑ e ∈ EC, G.weights e) :=
        mul_le_mul_of_nonneg_right (two_mul_weight_le_lambdaMax G e) hsum_pos.le

/-- Proposition 1 in the maximum form displayed in the letter. -/
theorem kappa_bound_combined (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) (emax : Fin m)
    (hconn : G.CombinatoriallyConnected) :
    β * (d : ℝ) ^ 2 * max G.totalWeight ((n : ℝ) * G.weights emax) /
        (∑ e ∈ EC, G.weights e) ≤
      effectiveConditionNumber G (fun _ ↦ 1) := by
  rcases le_total G.totalWeight ((n : ℝ) * G.weights emax) with h | h
  · rw [max_eq_right h]
    exact A.kappa_bound_edge β hβ hVS_size hVT_size emax hconn
  · rw [max_eq_left h]
    exact A.kappa_bound_totalWeight β hβ hVS_size hVT_size hconn

/-- The maximum form implies the topology only expression `β d² n / |E_C|`, the second
inequality displayed in the letter. -/
theorem topological_le_combined (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) (emax : Fin m)
    (hmax : ∀ e, G.weights e ≤ G.weights emax) (hconn : G.CombinatoriallyConnected) :
    β * (d : ℝ) ^ 2 * n / (EC.card : ℝ) ≤
      β * (d : ℝ) ^ 2 * max G.totalWeight ((n : ℝ) * G.weights emax) /
        (∑ e ∈ EC, G.weights e) := by
  have hsum_pos := A.corridorWeight_pos β hβ hVS_size hVT_size hconn
  have hEC_nonempty : EC.Nonempty := by
    by_contra hEC
    rw [Finset.not_nonempty_iff_eq_empty.mp hEC, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  have hcard_pos : (0 : ℝ) < EC.card := by exact_mod_cast Finset.card_pos.mpr hEC_nonempty
  have hsum_le : ∑ e ∈ EC, G.weights e ≤ (EC.card : ℝ) * G.weights emax := by
    calc ∑ e ∈ EC, G.weights e ≤ ∑ _e ∈ EC, G.weights emax :=
          Finset.sum_le_sum fun e _ ↦ hmax e
      _ = (EC.card : ℝ) * G.weights emax := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfactor : 0 ≤ β * (d : ℝ) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ hcard_pos hsum_pos]
  calc β * (d : ℝ) ^ 2 * n * (∑ e ∈ EC, G.weights e)
      ≤ β * (d : ℝ) ^ 2 * n * ((EC.card : ℝ) * G.weights emax) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hfactor hn_nonneg)
    _ = β * (d : ℝ) ^ 2 * ((n : ℝ) * G.weights emax) * (EC.card : ℝ) := by ring
    _ ≤ β * (d : ℝ) ^ 2 * max G.totalWeight ((n : ℝ) * G.weights emax) * (EC.card : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hfactor) hcard_pos.le

/-- The topology only form of Proposition 1: `κ₊(B) ≥ β d² n / |E_C|` for every positive choice
of the branch weights. -/
theorem kappa_bound_topological (A : DistantAreas G VS VT d EC) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (hconn : G.CombinatoriallyConnected) :
    β * (d : ℝ) ^ 2 * n / (EC.card : ℝ) ≤ effectiveConditionNumber G (fun _ ↦ 1) := by
  have hsum_pos := A.corridorWeight_pos β hβ hVS_size hVT_size hconn
  have hm : 0 < m := by
    by_contra hm
    have hEC : EC = ∅ := by
      ext e
      exact absurd e.pos (by omega)
    rw [hEC, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨emax, hmax, _⟩ := exists_maxWeight_lambdaMax_bound G hm
  exact (A.topological_le_combined β hβ hVS_size hVT_size emax hmax hconn).trans
    (A.kappa_bound_combined β hβ hVS_size hVT_size emax hconn)

/-- Proposition 1 for the grounded matrix with half the constant. -/
theorem grounded_kappa_bound_combined (A : DistantAreas G VS VT d EC) (r : Fin n) (β : ℝ)
    (hβ : 0 < β) (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (emax : Fin m) (hmax : ∀ e, G.weights e ≤ G.weights emax)
    (hconn : G.CombinatoriallyConnected) :
    max (β / 2 * (d : ℝ) ^ 2 * G.totalWeight / (∑ e ∈ EC, G.weights e))
        (max (β / 2 * (d : ℝ) ^ 2 * ((n : ℝ) * G.weights emax) / (∑ e ∈ EC, G.weights e))
          (β / 2 * (d : ℝ) ^ 2 * n / (EC.card : ℝ))) ≤ groundedConditionNumber G r := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hn2 := A.one_lt_card hn β hβ hVS_size hVT_size
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast A.distance_pos
  have hbound := A.lambda2_mul_le β hβ hVS_size hVT_size
  have hsum_pos := A.corridorWeight_pos β hβ hVS_size hVT_size hconn
  have hc_pos : 0 < β * n * (d : ℝ) ^ 2 := mul_pos (mul_pos hβ hn_pos) (pow_pos hd_pos 2)
  have hW_nn : 0 ≤ G.totalWeight :=
    Finset.sum_nonneg fun e _ ↦ (G.weights_pos e).le
  have htotal : β / 2 * (d : ℝ) ^ 2 * G.totalWeight / (∑ e ∈ EC, G.weights e) ≤
      groundedConditionNumber G r := by
    have htransfer := groundedConditionNumber_ge_of_lambda2_mul_le G r hconn hn2
      (β * n * (d : ℝ) ^ 2) (2 * ∑ e ∈ EC, G.weights e) (G.totalWeight / n) hc_pos
      (div_nonneg hW_nn hn_pos.le)
      (totalWeight_div_card_le_groundedEigenvalueMax G r hn2) hbound
    convert htransfer using 1
    field_simp
  have hedge : β / 2 * (d : ℝ) ^ 2 * ((n : ℝ) * G.weights emax) /
      (∑ e ∈ EC, G.weights e) ≤ groundedConditionNumber G r := by
    have htransfer := groundedConditionNumber_ge_of_lambda2_mul_le G r hconn hn2
      (β * n * (d : ℝ) ^ 2) (2 * ∑ e ∈ EC, G.weights e) (G.weights emax) hc_pos
      (G.weights_pos emax).le (edgeWeight_le_groundedEigenvalueMax G r emax) hbound
    convert htransfer using 1
    field_simp
  have htopological : β / 2 * (d : ℝ) ^ 2 * n / (EC.card : ℝ) ≤
      groundedConditionNumber G r := by
    have hhalf := A.topological_le_combined (β / 2) (half_pos hβ)
      (le_trans (by nlinarith [hβ, hn_pos]) hVS_size)
      (le_trans (by nlinarith [hβ, hn_pos]) hVT_size) emax hmax hconn
    refine hhalf.trans ?_
    rcases le_total G.totalWeight ((n : ℝ) * G.weights emax) with h | h
    · rw [max_eq_right h]
      exact hedge
    · rw [max_eq_left h]
      exact htotal
  exact max_le htotal (max_le hedge htopological)

end DistantAreas

/-- The graph distance to the first area is a level function. If every bus of `VS` is at
distance at least `d` from every bus of `VT`, and every branch outside `EC` has both ends in
`VS` or both ends in `VT`, then the hypotheses of Proposition 1 hold. -/
theorem exists_distantAreas_of_dist (G : WeightedGraph n m)
    (hconn : G.CombinatoriallyConnected)
    (VS VT : Finset (Fin n)) (d : ℕ) (hd : 0 < d) (hne : VS.Nonempty)
    (hdist : ∀ u ∈ VS, ∀ v ∈ VT, d ≤ G.toSimpleGraph.dist u v)
    (EC : Finset (Fin m))
    (hinside : ∀ e ∉ EC,
      (G.posEndpoint e ∈ VS ∧ G.negEndpoint e ∈ VS) ∨
        (G.posEndpoint e ∈ VT ∧ G.negEndpoint e ∈ VT)) :
    Nonempty (DistantAreas G VS VT d EC) := by
  have hconn' : G.toSimpleGraph.Connected := hconn
  let level : Fin n → ℕ := fun v ↦ VS.inf' hne fun u ↦ G.toSimpleGraph.dist u v
  have hlevel_le : ∀ v, ∀ u ∈ VS, level v ≤ G.toSimpleGraph.dist u v := by
    intro v u hu
    exact Finset.inf'_le (fun u ↦ G.toSimpleGraph.dist u v) hu
  have hleft : ∀ v ∈ VS, level v = 0 := by
    intro v hv
    have h := hlevel_le v v hv
    rw [SimpleGraph.dist_self] at h
    exact Nat.le_zero.mp h
  have hright : ∀ v ∈ VT, d ≤ level v := by
    intro v hv
    change d ≤ VS.inf' hne fun u ↦ G.toSimpleGraph.dist u v
    rw [Finset.le_inf'_iff]
    intro u hu
    exact hdist u hu v hv
  have hadj_step : ∀ a b, G.toSimpleGraph.Adj b a → level a ≤ level b + 1 := by
    intro a b hadj
    obtain ⟨u, hu, hub⟩ := Finset.exists_mem_eq_inf' hne fun u ↦ G.toSimpleGraph.dist u b
    have htri : G.toSimpleGraph.dist u a ≤
        G.toSimpleGraph.dist u b + G.toSimpleGraph.dist b a := hconn'.dist_triangle
    have hone : G.toSimpleGraph.dist b a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hb : level b = G.toSimpleGraph.dist u b := hub
    have ha := hlevel_le a u hu
    omega
  refine ⟨{
    level := level
    distance_pos := hd
    left_level := hleft
    right_level := hright
    step := fun e ↦ ⟨hadj_step _ _ (G.posEndpoint_adj_negEndpoint e).symm,
      hadj_step _ _ (G.posEndpoint_adj_negEndpoint e)⟩
    flat := ?_ }⟩
  intro e he
  rcases hinside e he with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hleft _ hp, hleft _ hq]
  · rw [min_eq_right (hright _ hp), min_eq_right (hright _ hq)]

namespace CorridorTopology

variable {G : WeightedGraph n m} {VS VT : Finset (Fin n)} {ℓ : ℕ} {p : Fin ℓ → Fin n}
  {EP : Finset (Fin m)}

/-- The corridor of the submitted letter is a pair of distant areas. The level of a path bus is
its position, the first area has level zero and the second has level `ℓ - 1`. -/
def distantAreas (C : CorridorTopology G VS VT ℓ p EP) :
    DistantAreas G VS VT (ℓ - 1) EP := by
  classical
  have hℓ : 2 ≤ ℓ := C.length_two
  let level : Fin n → ℕ := fun v ↦
    if h : ∃ i : Fin ℓ, p i = v then (Classical.choose h).val
    else if v ∈ VS then 0 else ℓ - 1
  have hpath : ∀ i : Fin ℓ, level (p i) = i.val := by
    intro i
    have hex : ∃ j : Fin ℓ, p j = p i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := C.path_injective (Classical.choose_spec hex)
    simp only [level]
    rw [dite_eq_left hex, hch]
  have hVS : ∀ v ∈ VS, level v = 0 := by
    intro v hv
    have hnex : ¬∃ i : Fin ℓ, p i = v := by
      rintro ⟨i, rfl⟩
      exact C.path_disjoint_left i hv
    simp only [level]
    rw [dite_eq_right hnex, ite_eq_left hv]
  have hVT : ∀ v ∈ VT, level v = ℓ - 1 := by
    intro v hv
    have hnex : ¬∃ i : Fin ℓ, p i = v := by
      rintro ⟨i, rfl⟩
      exact C.path_disjoint_right i hv
    have hvS : v ∉ VS := Finset.disjoint_right.mp C.bulks_disjoint hv
    simp only [level]
    rw [dite_eq_right hnex, ite_eq_right hvS]
  have hfirst : ∀ v, (v ∈ VS ∨ v = p ⟨0, by omega⟩) → level v = 0 := by
    rintro v (hv | rfl)
    · exact hVS v hv
    · exact hpath _
  have hlast : ∀ v, (v ∈ VT ∨ v = p ⟨ℓ - 1, by omega⟩) → level v = ℓ - 1 := by
    rintro v (hv | rfl)
    · exact hVT v hv
    · exact hpath _
  have hnonpath : ∀ e ∉ EP, level (G.posEndpoint e) = level (G.negEndpoint e) := by
    intro e he
    rcases C.nonpath_internal e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hfirst _ h1, hfirst _ h2]
    · rw [hlast _ h1, hlast _ h2]
  exact
    { level := level
      distance_pos := by omega
      left_level := hVS
      right_level := fun v hv ↦ (hVT v hv).ge
      step := by
        intro e
        by_cases he : e ∈ EP
        · obtain ⟨i, hi, hor⟩ := C.path_branch e he
          rcases hor with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
          · rw [hpos, hneg, hpath, hpath]
            constructor <;> simp only <;> omega
          · rw [hpos, hneg, hpath, hpath]
            constructor <;> simp only <;> omega
        · rw [hnonpath e he]
          exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      flat := fun e he ↦ by rw [hnonpath e he] }

/-- The corridor bound with the constant `β`, in the maximum form of the letter. -/
theorem kappa_bound_combined_beta (C : CorridorTopology G VS VT ℓ p EP) (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ)) (emax : Fin m)
    (hconn : G.CombinatoriallyConnected) :
    β * ((ℓ : ℝ) - 1) ^ 2 * max G.totalWeight ((n : ℝ) * G.weights emax) /
        (∑ e ∈ EP, G.weights e) ≤
      effectiveConditionNumber G (fun _ ↦ 1) := by
  have hcast : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by norm_num) C.length_two), Nat.cast_one]
  have h := C.distantAreas.kappa_bound_combined β hβ hVS_size hVT_size emax hconn
  rwa [hcast] at h

/-- The topology only corridor expression `β n (ℓ - 1)` is at most the maximum form. -/
theorem topological_le_combined_beta (C : CorridorTopology G VS VT ℓ p EP) (β : ℝ)
    (hβ : 0 < β) (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (emax : Fin m) (hmax : ∀ e, G.weights e ≤ G.weights emax)
    (hconn : G.CombinatoriallyConnected) :
    β * n * ((ℓ : ℝ) - 1) ≤
      β * ((ℓ : ℝ) - 1) ^ 2 * max G.totalWeight ((n : ℝ) * G.weights emax) /
        (∑ e ∈ EP, G.weights e) := by
  have hcast : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by norm_num) C.length_two), Nat.cast_one]
  have hlength_pos : (0 : ℝ) < (ℓ : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast C.length_two)
  have h := C.distantAreas.topological_le_combined β hβ hVS_size hVT_size emax hmax hconn
  rw [C.pathEdge_card, hcast] at h
  have hsimp : β * ((ℓ : ℝ) - 1) ^ 2 * n / ((ℓ : ℝ) - 1) = β * n * ((ℓ : ℝ) - 1) := by
    field_simp
  rwa [hsimp] at h

/-- The topology only corridor bound `κ₊(B) ≥ β n (ℓ - 1)`. -/
theorem kappa_bound_topological_beta (C : CorridorTopology G VS VT ℓ p EP) (β : ℝ)
    (hβ : 0 < β) (hVS_size : β * n ≤ (VS.card : ℝ)) (hVT_size : β * n ≤ (VT.card : ℝ))
    (hconn : G.CombinatoriallyConnected) :
    β * n * ((ℓ : ℝ) - 1) ≤ effectiveConditionNumber G (fun _ ↦ 1) := by
  have hm : 0 < m := by
    have hsub : 0 < ℓ - 1 := Nat.sub_pos_iff_lt.mpr
      (lt_of_lt_of_le (by norm_num : 1 < 2) C.length_two)
    exact Fin.pos_iff_nonempty.mpr ⟨C.pathEdge ⟨0, hsub⟩⟩
  obtain ⟨emax, hmax, _⟩ := exists_maxWeight_lambdaMax_bound G hm
  exact (C.topological_le_combined_beta β hβ hVS_size hVT_size emax hmax hconn).trans
    (C.kappa_bound_combined_beta β hβ hVS_size hVT_size emax hconn)

end CorridorTopology

/-- The topology only corridor bound with the constant `β` holds surely for random positive
susceptances with an arbitrary joint distribution. -/
theorem corridor_topological_bound_beta_surely {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (G : WeightedGraph n m) (weight : Ω → Fin m → ℝ) (hpos : ∀ ω e, 0 < weight ω e)
    (VS VT : Finset (Fin n)) (ℓ : ℕ) (p : Fin ℓ → Fin n)
    (EP : Finset (Fin m)) (C : CorridorTopology G VS VT ℓ p EP)
    (β : ℝ) (hβ : 0 < β)
    (hVS_size : β * n ≤ (VS.card : ℝ))
    (hVT_size : β * n ≤ (VT.card : ℝ))
    (hconn : G.CombinatoriallyConnected) :
    μ.real {ω | β * n * ((ℓ : ℝ) - 1) ≤
      effectiveConditionNumber (G.withWeights (weight ω) (hpos ω)) (fun _ ↦ 1)} = 1 := by
  have hall : {ω | β * n * ((ℓ : ℝ) - 1) ≤
      effectiveConditionNumber (G.withWeights (weight ω) (hpos ω)) (fun _ ↦ 1)} =
        Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (C.withWeights (weight ω) (hpos ω)).kappa_bound_topological_beta β hβ hVS_size
      hVT_size ((G.withWeights_combinatoriallyConnected_iff _ _).mpr hconn)
  rw [hall]
  exact MeasureTheory.probReal_univ

end
