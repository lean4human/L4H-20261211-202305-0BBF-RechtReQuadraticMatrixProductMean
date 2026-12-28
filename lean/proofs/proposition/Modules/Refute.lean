import Average
import Orbit
namespace Nine
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem contradiction_norm : ¬ ‖avg‖ ≤ 1 := by
  intro h
  have u := op_est avg h
  have b : ∀ f ∈ chosen, (9:ℝ) < ones ⬝ᵥ sqB f *ᵥ ones := by
    intro f hf
    rw [transform]
    exact orbit f (mem_filter.mp hf).2 ones (by simp [total,I,ones]) (fun _ => rfl) unit_energy
  have hn : chosen.Nonempty := card_pos.mp (by rw [count]; exact Nat.factorial_pos _)
  have lt := sum_lt_sum_of_nonempty hn b
  rw [sum_const,count,nsmul_eq_mul] at lt
  rw [avg,smul_mulVec,dotProduct_smul,sum_mulVec,dotProduct_sum,
    smul_eq_mul,one_div,inv_mul_le_iff₀ (by exact_mod_cast Nat.factorial_pos 9)] at u
  exact lt.not_ge u

theorem replacement : ((9:ℝ)^9)⁻¹ • (∑ f : I → I, sqB f) = (1:M) := by
  rw [all_sq,inv_smul_smul₀ (by norm_num : (9:ℝ)^9 ≠ 0)]
end
end Nine
