/-
Copyright (c) 2026 Cameron Khanpour and Samuel Talkington. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Cameron Khanpour, Samuel Talkington
-/
import PowerFlowLimits.CutBounds

/-!
# Rayleigh bounds on the second Laplacian eigenvalue

Every balanced test vector `x` gives `λ₂(B) ‖x‖² ≤ xᵀ B x`. The cut, corridor, and planar bounds
of the letter are instances with different test vectors. The two forms below are used by the
revised Proposition 1 and by the planar bound of Corollary 1(ii).
-/

open Finset BigOperators

noncomputable section

variable {n m : ℕ}

/-- Rayleigh bound for a balanced vector: `λ₂ ‖x‖² ≤ xᵀ B x`. -/
theorem lambda2_mul_sq_le_energy_of_balanced (G : WeightedGraph n m) (x : Fin n → ℝ)
    (hx : ∑ v, x v = 0) :
    laplacian_eigenvalue₂ G (fun _ ↦ 1) * ∑ v, x v ^ 2 ≤
      ∑ e, G.weights e * (voltageDrop G x e) ^ 2 := by
  have hQ : ∑ v, (∑ w, G.laplacian (fun _ ↦ 1) v w * x w) * x v =
      ∑ e, G.weights e * (voltageDrop G x e) ^ 2 := by
    have hcomm : ∑ v, (∑ w, G.laplacian (fun _ ↦ 1) v w * x w) * x v =
        ∑ v, x v * ∑ w, G.laplacian (fun _ ↦ 1) v w * x w := by
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hcomm, laplacian_quadratic]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hQ_nonneg : 0 ≤ ∑ e, G.weights e * (voltageDrop G x e) ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (G.weights_pos e).le (sq_nonneg _)
  by_cases hzero : ∑ v, x v ^ 2 = 0
  · rw [hzero, mul_zero]
    exact hQ_nonneg
  · have hpos : 0 < ∑ v, x v ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ ↦ sq_nonneg _) (Ne.symm hzero)
    have hle : laplacian_eigenvalue₂ G (fun _ ↦ 1) ≤
        (∑ e, G.weights e * (voltageDrop G x e) ^ 2) / ∑ v, x v ^ 2 := by
      have h_eq : laplacian_eigenvalue₂ G (fun _ ↦ 1) =
          sSup {r : ℝ | ∀ (z : Fin n → ℝ), ∑ i, z i = 0 →
            r * (∑ i, z i ^ 2) ≤
              ∑ i, (∑ j, G.laplacian (fun _ ↦ 1) i j * z j) * z i} := by
        unfold laplacian_eigenvalue₂
        rfl
      rw [h_eq]
      refine csSup_le (lambda2_set_nonempty G) fun r hr ↦ ?_
      have h := hr x hx
      rw [hQ] at h
      exact (le_div_iff₀ hpos).mpr h
    exact (le_div_iff₀ hpos).mp hle

/-- Rayleigh bound for a centred potential: `λ₂ ‖x - mean(x)‖² ≤ xᵀ B x`. -/
theorem lambda2_mul_proj_sq_le_energy (G : WeightedGraph n m) (x : Fin n → ℝ) (hn : 0 < n) :
    laplacian_eigenvalue₂ G (fun _ ↦ 1) * ∑ v, proj x v ^ 2 ≤
      ∑ e, G.weights e * (voltageDrop G x e) ^ 2 := by
  have hvd : ∀ e, voltageDrop G (proj x) e = voltageDrop G x e := by
    intro e
    rw [voltageDrop_eq_endpoint_diff, voltageDrop_eq_endpoint_diff]
    simp only [proj]
    ring
  have h := lambda2_mul_sq_le_energy_of_balanced G (proj x) (proj_sum_zero x hn)
  refine h.trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun e _ ↦ by rw [hvd e]

end
