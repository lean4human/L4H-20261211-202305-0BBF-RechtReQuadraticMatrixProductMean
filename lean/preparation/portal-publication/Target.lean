import Mathlib

open scoped Matrix.Norms.L2Operator

/-- Recht and Ré, Conjecture 3.1, equation (3.2), in arXiv:1202.4184v1. -/
noncomputable def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n d k : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ),
      0 < n → 0 < d → k ≤ n →
      (∀ j, (A j).PosSemidef) →
      let tuples : Finset (Fin k → Fin n) := Finset.univ
      let distinctTuples := tuples.filter (fun i => Function.Injective i)
      let squaredProduct (i : Fin k → Fin n) : Matrix (Fin d) (Fin d) ℝ :=
        let product := (List.ofFn (fun j => A (i j))).reverse.prod
        product.transpose * product
      let withoutReplacement :=
        (((n - k).factorial : ℝ) / (n.factorial : ℝ)) • distinctTuples.sum squaredProduct
      let withReplacement :=
        (((n : ℝ) ^ k)⁻¹) • tuples.sum squaredProduct
      ‖withoutReplacement‖ ≤ ‖withReplacement‖
