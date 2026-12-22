/-
Copyright (c) 2026 Cameron Khanpour and Samuel Talkington. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Cameron Khanpour, Samuel Talkington
-/
import PowerFlowLimits.QueryHardness

/-!
# Proposition 2(iii) in relative error

The revised Proposition 2(iii) concerns an estimate of a bus observable `(θᵢ / ‖θ‖)²` or a branch
observable `((θᵢ - θⱼ) / ‖θ‖)²` to relative error `δ < 1 / 3`. Its proof adds a third injection
`p₀ = u`, the fast mode itself, to the hard pair `p± = (κ u ± v) / √(κ² + 1)`. The normalized
solutions are `u` and `(u ± v) / √2`.

This module proves the deterministic content of that argument. The third input lies within
`1 / κ` of each of `p±`. With `(x, y)` the values of the two modes at the bus, or their
differences across the branch, the observable takes the values `x²` and `(x ± y)² / 2`. If `x`
and `y` are not both zero, then `x²` and one of the other two differ by a factor of at least
two, and estimates of relative error below `1 / 3` of two such values never coincide. The hybrid
argument then turns the input distance into a query lower bound.
-/

open Finset BigOperators
open Matrix
open scoped Matrix

noncomputable section

namespace RHSQueryHardness

/-- The two mode coordinates `(1, 0)` embed to the fast mode. -/
theorem BalancedModePair.embed_preparationBasis {d : ℕ} (P : BalancedModePair d) :
    P.embed preparationBasis = P.fast := by
  ext i
  simp [BalancedModePair.embed, preparationBasis]

private theorem sq_mul_coordinate_gap_le_one (κ : ℝ) (hκ : 0 < κ) :
    κ ^ 2 * ((κ / Real.sqrt (κ ^ 2 + 1) - 1) ^ 2 + (1 / Real.sqrt (κ ^ 2 + 1)) ^ 2) ≤ 1 := by
  have hpos : 0 < κ ^ 2 + 1 := by positivity
  set s : ℝ := Real.sqrt (κ ^ 2 + 1) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = κ ^ 2 + 1 := Real.sq_sqrt hpos.le
  have hκs : κ ≤ s := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : (κ - s) / s = κ / s - 1 := by rw [sub_div, div_self hs_ne]
  have hsum : (κ / s - 1) ^ 2 + (1 / s) ^ 2 = ((κ - s) ^ 2 + 1) / s ^ 2 := by
    rw [← h1, div_pow, div_pow, one_pow, ← add_div]
  have hid : s ^ 2 - κ ^ 2 * ((κ - s) ^ 2 + 1) = s * (s - κ) * (1 + κ * (s - κ)) := by
    linear_combination (κ ^ 2 - κ * s) * hs_sq
  have hgap : 0 ≤ s - κ := sub_nonneg.mpr hκs
  have hnonneg : 0 ≤ s * (s - κ) * (1 + κ * (s - κ)) :=
    mul_nonneg (mul_nonneg hs_pos.le hgap)
      (add_nonneg zero_le_one (mul_nonneg hκ.le hgap))
  rw [hsum, ← mul_div_assoc, div_le_one (pow_pos hs_pos 2)]
  linarith

/-- The hard input `p₊` lies within `1 / κ` of the fast mode, in coordinates. -/
theorem preparedPlus_sqDistance_basis (κ : ℝ) (hκ : 0 < κ) :
    κ ^ 2 * sqDistance (preparedPlus κ) preparationBasis ≤ 1 := by
  have hval : sqDistance (preparedPlus κ) preparationBasis =
      (κ / Real.sqrt (κ ^ 2 + 1) - 1) ^ 2 + (1 / Real.sqrt (κ ^ 2 + 1)) ^ 2 := by
    simp [sqDistance, sqNorm, dotProduct, preparedPlus, preparationBasis, Fin.sum_univ_two]
    ring
  rw [hval]
  exact sq_mul_coordinate_gap_le_one κ hκ

/-- The hard input `p₋` lies within `1 / κ` of the fast mode, in coordinates. -/
theorem preparedMinus_sqDistance_basis (κ : ℝ) (hκ : 0 < κ) :
    κ ^ 2 * sqDistance (preparedMinus κ) preparationBasis ≤ 1 := by
  have hval : sqDistance (preparedMinus κ) preparationBasis =
      (κ / Real.sqrt (κ ^ 2 + 1) - 1) ^ 2 + (1 / Real.sqrt (κ ^ 2 + 1)) ^ 2 := by
    simp [sqDistance, sqNorm, dotProduct, preparedMinus, preparationBasis, Fin.sum_univ_two]
    ring
  rw [hval]
  exact sq_mul_coordinate_gap_le_one κ hκ

/-- `‖p₊ - u‖ ≤ 1 / κ` for the third injection `p₀ = u`. -/
theorem balancedPreparedPlus_sqDistance_fast {d : ℕ} (P : BalancedModePair d) (κ : ℝ)
    (hκ : 0 < κ) :
    κ ^ 2 * sqDistance (balancedPreparedPlus P κ) P.fast ≤ 1 := by
  have h : sqDistance (balancedPreparedPlus P κ) P.fast =
      sqDistance (preparedPlus κ) preparationBasis := by
    calc sqDistance (balancedPreparedPlus P κ) P.fast
        = sqDistance (P.embed (preparedPlus κ)) (P.embed preparationBasis) := by
          rw [P.embed_preparationBasis]
          rfl
      _ = sqDistance (preparedPlus κ) preparationBasis := P.embed_sqDistance _ _
  rw [h]
  exact preparedPlus_sqDistance_basis κ hκ

/-- `‖p₋ - u‖ ≤ 1 / κ` for the third injection `p₀ = u`. -/
theorem balancedPreparedMinus_sqDistance_fast {d : ℕ} (P : BalancedModePair d) (κ : ℝ)
    (hκ : 0 < κ) :
    κ ^ 2 * sqDistance (balancedPreparedMinus P κ) P.fast ≤ 1 := by
  have h : sqDistance (balancedPreparedMinus P κ) P.fast =
      sqDistance (preparedMinus κ) preparationBasis := by
    calc sqDistance (balancedPreparedMinus P κ) P.fast
        = sqDistance (P.embed (preparedMinus κ)) (P.embed preparationBasis) := by
          rw [P.embed_preparationBasis]
          rfl
      _ = sqDistance (preparedMinus κ) preparationBasis := P.embed_sqDistance _ _
  rw [h]
  exact preparedMinus_sqDistance_basis κ hκ

theorem balancedSolutionPlus_apply {d : ℕ} (P : BalancedModePair d) (v : Fin d) :
    balancedSolutionPlus P v = (P.fast v + P.slow v) / Real.sqrt 2 := by
  simp [balancedSolutionPlus, BalancedModePair.embed, solutionPlus]
  ring

theorem balancedSolutionMinus_apply {d : ℕ} (P : BalancedModePair d) (v : Fin d) :
    balancedSolutionMinus P v = (P.fast v - P.slow v) / Real.sqrt 2 := by
  simp [balancedSolutionMinus, BalancedModePair.embed, solutionMinus]
  ring

/-- Estimates of relative error `δ < 1 / 3` of two values that differ by a factor of at least
two are ordered like the values. -/
theorem relative_estimates_separated (large small estimateLarge estimateSmall δ : ℝ)
    (hlarge : 0 < large) (hgap : 2 * small ≤ large) (hδ : δ < 1 / 3)
    (hL : |estimateLarge - large| ≤ δ * large)
    (hS : |estimateSmall - small| ≤ δ * small) :
    estimateSmall < estimateLarge := by
  have hδ_nonneg : 0 ≤ δ := by
    by_contra h
    push Not at h
    have hneg : δ * large < 0 := mul_neg_of_neg_of_pos h hlarge
    linarith [abs_nonneg (estimateLarge - large)]
  have hL' := (abs_le.mp hL).1
  have hS' := (abs_le.mp hS).2
  have h1 : δ * small ≤ δ * (large / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ_nonneg
  have h2 : 3 * δ * large < large := by
    have := mul_lt_mul_of_pos_right hδ hlarge
    linarith
  linarith

private theorem factor_two_gap_same_sign (x y : ℝ) (hsign : 0 ≤ x * y)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (0 < (x + y) ^ 2 / 2 ∧ 2 * x ^ 2 ≤ (x + y) ^ 2 / 2) ∨
      (0 < x ^ 2 ∧ 2 * ((x - y) ^ 2 / 2) ≤ x ^ 2) := by
  have hprod : x * y = |x| * |y| := by rw [← abs_mul, abs_of_nonneg hsign]
  have hxx : x ^ 2 = |x| * |x| := by rw [abs_mul_abs_self]; ring
  have hyy : y ^ 2 = |y| * |y| := by rw [abs_mul_abs_self]; ring
  by_cases hcmp : x ^ 2 ≤ y ^ 2
  · left
    have habs : |x| ≤ |y| := sq_le_sq.mp hcmp
    have hxxy : x ^ 2 ≤ x * y := by
      rw [hxx, hprod]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg x)
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with h | h
      · have := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
        linarith [sq_nonneg y]
      · have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h))
        linarith [sq_nonneg x]
    have hexpand : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    constructor <;> rw [hexpand] <;> linarith
  · right
    push Not at hcmp
    have habs : |y| ≤ |x| := sq_le_sq.mp hcmp.le
    have hyxy : y ^ 2 ≤ x * y := by
      rw [hyy, hprod]
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg y)
    have hexpand : (x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2 := by ring
    refine ⟨lt_of_le_of_lt (sq_nonneg y) hcmp, ?_⟩
    rw [hexpand]
    linarith

/-- The values `x²` and `(x ± y)² / 2` of a local observable on the three hard injections are
never all within a factor of two of each other. Hence for one of the two signs, estimates of
relative error `δ < 1 / 3` of `x²` and of `(x ± y)² / 2` cannot coincide. -/
theorem relative_estimates_distinguish (x y δ : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) (hδ : δ < 1 / 3) :
    (∀ a b : ℝ, |a - x ^ 2| ≤ δ * x ^ 2 →
        |b - (x + y) ^ 2 / 2| ≤ δ * ((x + y) ^ 2 / 2) → a ≠ b) ∨
      (∀ a b : ℝ, |a - x ^ 2| ≤ δ * x ^ 2 →
        |b - (x - y) ^ 2 / 2| ≤ δ * ((x - y) ^ 2 / 2) → a ≠ b) := by
  by_cases hsign : 0 ≤ x * y
  · rcases factor_two_gap_same_sign x y hsign hxy with ⟨hpos, hgap⟩ | ⟨hpos, hgap⟩
    · left
      intro a b ha hb
      exact ne_of_lt (relative_estimates_separated _ _ b a δ hpos hgap hδ hb ha)
    · right
      intro a b ha hb
      exact ne_of_gt (relative_estimates_separated _ _ a b δ hpos hgap hδ ha hb)
  · have hsign' : 0 ≤ x * (-y) := by
      push Not at hsign
      linarith
    have hxy' : x ≠ 0 ∨ -y ≠ 0 := by
      rcases hxy with h | h
      · exact Or.inl h
      · exact Or.inr (neg_ne_zero.mpr h)
    have hsub : x + -y = x - y := by ring
    have hadd : x - -y = x + y := by ring
    rcases factor_two_gap_same_sign x (-y) hsign' hxy' with ⟨hpos, hgap⟩ | ⟨hpos, hgap⟩
    · right
      rw [hsub] at hpos hgap
      intro a b ha hb
      exact ne_of_lt (relative_estimates_separated _ _ b a δ hpos hgap hδ hb ha)
    · left
      rw [hadd] at hgap
      intro a b ha hb
      exact ne_of_gt (relative_estimates_separated _ _ a b δ hpos hgap hδ ha hb)

/-- The deterministic content of Proposition 2(iii). For a bus or branch observable that does not
vanish on both modes, one of the two hard inputs `p±` lies within `1 / κ` of the third input
`p₀ = u`, while estimates of relative error `δ < 1 / 3` of the observable on the two normalized
solutions never coincide. -/
theorem relativeObservable_hardInput {d : ℕ} (P : BalancedModePair d) (κ : ℝ) (hκ : 0 < κ)
    (isBranch : Bool) (i j : Fin d)
    (hseen : (if isBranch then P.fast i - P.fast j else P.fast i) ≠ 0 ∨
      (if isBranch then P.slow i - P.slow j else P.slow i) ≠ 0)
    (δ : ℝ) (hδ : δ < 1 / 3) :
    ∃ input solution : Fin d → ℝ,
      ((input = balancedPreparedPlus P κ ∧ solution = balancedSolutionPlus P) ∨
        (input = balancedPreparedMinus P κ ∧ solution = balancedSolutionMinus P)) ∧
      κ ^ 2 * sqDistance input P.fast ≤ 1 ∧
      ∀ estimateFast estimate : ℝ,
        |estimateFast - (if isBranch then (P.fast i - P.fast j) ^ 2 else (P.fast i) ^ 2)| ≤
            δ * (if isBranch then (P.fast i - P.fast j) ^ 2 else (P.fast i) ^ 2) →
          |estimate - (if isBranch then (solution i - solution j) ^ 2 else (solution i) ^ 2)| ≤
            δ * (if isBranch then (solution i - solution j) ^ 2 else (solution i) ^ 2) →
          estimateFast ≠ estimate := by
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the values of the observable on the two normalized solutions
  have hvalue : ∀ x y : ℝ, ((x + y) / Real.sqrt 2) ^ 2 = (x + y) ^ 2 / 2 ∧
      ((x - y) / Real.sqrt 2) ^ 2 = (x - y) ^ 2 / 2 := by
    intro x y
    constructor <;> rw [div_pow, hsqrt2]
  cases isBranch
  · simp only [Bool.false_eq_true, ite_false] at hseen ⊢
    rcases relative_estimates_distinguish (P.fast i) (P.slow i) δ hseen hδ with h | h
    · refine ⟨balancedPreparedPlus P κ, balancedSolutionPlus P, Or.inl ⟨rfl, rfl⟩,
        balancedPreparedPlus_sqDistance_fast P κ hκ, ?_⟩
      intro a b ha hb
      rw [balancedSolutionPlus_apply, (hvalue _ _).1] at hb
      exact h a b ha hb
    · refine ⟨balancedPreparedMinus P κ, balancedSolutionMinus P, Or.inr ⟨rfl, rfl⟩,
        balancedPreparedMinus_sqDistance_fast P κ hκ, ?_⟩
      intro a b ha hb
      rw [balancedSolutionMinus_apply, (hvalue _ _).2] at hb
      exact h a b ha hb
  · simp only [ite_true] at hseen ⊢
    have hplus : balancedSolutionPlus P i - balancedSolutionPlus P j =
        ((P.fast i - P.fast j) + (P.slow i - P.slow j)) / Real.sqrt 2 := by
      rw [balancedSolutionPlus_apply, balancedSolutionPlus_apply]
      ring
    have hminus : balancedSolutionMinus P i - balancedSolutionMinus P j =
        ((P.fast i - P.fast j) - (P.slow i - P.slow j)) / Real.sqrt 2 := by
      rw [balancedSolutionMinus_apply, balancedSolutionMinus_apply]
      ring
    rcases relative_estimates_distinguish (P.fast i - P.fast j) (P.slow i - P.slow j) δ
      hseen hδ with h | h
    · refine ⟨balancedPreparedPlus P κ, balancedSolutionPlus P, Or.inl ⟨rfl, rfl⟩,
        balancedPreparedPlus_sqDistance_fast P κ hκ, ?_⟩
      intro a b ha hb
      rw [hplus, (hvalue _ _).1] at hb
      exact h a b ha hb
    · refine ⟨balancedPreparedMinus P κ, balancedSolutionMinus P, Or.inr ⟨rfl, rfl⟩,
        balancedPreparedMinus_sqDistance_fast P κ hκ, ?_⟩
      intro a b ha hb
      rw [hminus, (hvalue _ _).2] at hb
      exact h a b ha hb

/-- Arithmetic conclusion of the hybrid argument for two inputs. If the prepared states are within
`1 / κ` of each other and telling them apart needs `1 ≤ C q ‖a - b‖`, then `q ≥ κ / C`. -/
theorem preparationPair_query_lower_bound (queries : ℕ) (distance constant κ gapSq : ℝ)
    (hκ : 0 < κ) (hconstant : 0 < constant) (hdistance : 0 ≤ distance)
    (hsq : distance ^ 2 = gapSq) (hclose : κ ^ 2 * gapSq ≤ 1)
    (hprogress : 1 ≤ constant * queries * distance) :
    κ / constant ≤ queries := by
  have hq_nonneg : (0 : ℝ) ≤ queries := Nat.cast_nonneg queries
  have hprod_nonneg : 0 ≤ κ * distance := mul_nonneg hκ.le hdistance
  have hprod_le : κ * distance ≤ 1 := by
    by_contra h
    push Not at h
    have hsq' : (κ * distance) ^ 2 ≤ 1 := by
      rw [mul_pow, hsq]
      exact hclose
    nlinarith
  rw [div_le_iff₀ hconstant]
  calc κ = κ * 1 := (mul_one κ).symm
    _ ≤ κ * (constant * queries * distance) := mul_le_mul_of_nonneg_left hprogress hκ.le
    _ = constant * queries * (κ * distance) := by ring
    _ ≤ constant * queries * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hconstant.le hq_nonneg)
    _ = queries * constant := by ring

end RHSQueryHardness

end
