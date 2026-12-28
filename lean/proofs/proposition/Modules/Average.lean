import Products
namespace Nine
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
def chosen := univ.filter (fun f : I → I => Function.Injective f)
def avg := ((1:ℝ)/Nat.factorial 9) • ∑ f ∈ chosen, sqB f

theorem count : chosen.card = Nat.factorial 9 := by
  let e : ↥chosen ≃ Equiv.Perm I := {
    toFun := fun f => Equiv.ofBijective f.val (Finite.injective_iff_bijective.mp
      (mem_filter.mp f.property).2)
    invFun := fun f => ⟨f,mem_filter.mpr ⟨mem_univ _,f.injective⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => by ext; rfl }
  simpa only [Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] using Fintype.card_congr e

def ones : V := fun _ => 1
theorem unit_energy : energy ones = 9 := by simp [energy,ones,dotProduct,I]

theorem op_est (A : M) (h : ‖A‖ ≤ 1) : ones ⬝ᵥ A *ᵥ ones ≤ 9 := by
  let x : EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm ones
  let y : EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm (A *ᵥ ones)
  have hy : ‖y‖ ≤ ‖x‖ := (A.l2_opNorm_mulVec x).trans
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg x))
  have ht : ‖x‖^2 = 9 := by
    rw [EuclideanSpace.norm_eq]
    simp [x,ones,I]
  have hu : inner ℝ y x ≤ ‖y‖*‖x‖ := real_inner_le_norm y x
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right hy (norm_nonneg x)).trans_eq
    (by rw [← pow_two,ht]))

theorem transform (f : I → I) :
    ones ⬝ᵥ sqB f *ᵥ ones = energy (prodB f *ᵥ ones) := by
  rw [sqB,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  rfl
end
end Nine
