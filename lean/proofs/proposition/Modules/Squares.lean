import MatrixBase
namespace Nine
open Matrix Finset
noncomputable section

theorem twice (i j : I) (x : V) :
    (B i *ᵥ (B i *ᵥ x)) j = x j +
      1148/3249*((if j=i then total x else 0) + x i - 2*total x/9) := by
  rw [act,total_act,act,act]
  by_cases h : j=i <;> simp [h,inc,bump] <;> ring

theorem sum_square : ∑ i, (B i)ᵀ * B i = (9:ℝ) • (1:M) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  ext j
  rw [sum_mulVec,smul_mulVec,one_mulVec]
  simp only [sym,← mulVec_mulVec,Finset.sum_apply,twice,sum_add_distrib,
    ← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,sum_ite_eq,mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
  unfold total
  ring

theorem energy_act (i : I) (x : V) :
    energy (B i *ᵥ x) = energy x + 2296/3249*total x*(x i-total x/9) := by
  have e : energy (B i *ᵥ x) = x ⬝ᵥ B i *ᵥ (B i *ᵥ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym]
    rfl
  rw [e]
  simp only [energy,dotProduct,twice,mul_add,mul_sub,mul_ite,mul_zero,
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_assoc,sum_ite_eq',mem_univ,ite_true,total]
  ring
end
end Nine
