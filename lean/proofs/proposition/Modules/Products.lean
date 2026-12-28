import Squares
namespace Nine
open Matrix Finset
noncomputable section
def prodB {n : ℕ} (f : Fin n → I) := (List.ofFn (fun j => B (f j))).reverse.prod
def sqB {n : ℕ} (f : Fin n → I) := (prodB f)ᵀ * prodB f

theorem rec_prod {n : ℕ} (f : Fin (n+1) → I) :
    prodB f = prodB (fun i : Fin n => f i.succ) * B (f 0) := by
  simp [prodB,List.ofFn_succ]

theorem all_sq (n : ℕ) : (∑ f : Fin n → I, sqB f) = ((9:ℝ)^n) • (1:M) := by
  induction n with
  | zero => simp [sqB,prodB]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp sqB,Fintype.sum_prod_type]
    have step (a : I) (f : Fin n → I) :
        sqB (Fin.consEquiv (fun _ : Fin (n+1) => I) (a,f)) = (B a)ᵀ * sqB f * B a := by
      unfold sqB
      rw [rec_prod,transpose_mul]
      simp [Fin.consEquiv_apply,mul_assoc]
    simp_rw [step,← Finset.sum_mul,← Finset.mul_sum,ih,mul_smul_comm,mul_one,smul_mul_assoc]
    rw [← Finset.smul_sum,sum_square,smul_smul,pow_succ]
end
end Nine
