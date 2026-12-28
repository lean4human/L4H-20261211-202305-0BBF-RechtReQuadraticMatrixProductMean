import Target
import Refute

open scoped Matrix.Norms.L2Operator

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have b := h 9 9 9 Nine.B (by decide) (by decide) le_rfl Nine.psd
  change ‖((↑(Nat.factorial (9-9)):ℝ)/↑(Nat.factorial 9)) •
    (∑ f ∈ Nine.chosen, Nine.sqB f)‖ ≤
    ‖((↑(9:ℕ):ℝ)^9)⁻¹ • (∑ f : Nine.I → Nine.I, Nine.sqB f)‖ at b
  rw [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,Nat.cast_ofNat,
    Nine.replacement,norm_one] at b
  exact Nine.contradiction_norm b
