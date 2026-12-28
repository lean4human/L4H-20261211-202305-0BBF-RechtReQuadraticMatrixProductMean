import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Inspired by C. De Sa, Random Reshuffling is Not Always Better (2020),
Section 2. The rational block parameters here are 41/57 and 14/57. -/
namespace Nine
open Matrix Finset
abbrev I := Fin 9
abbrev V := I → ℝ
abbrev M := Matrix I I ℝ
noncomputable section

def total (x : V) := ∑ j, x j
def energy (x : V) := x ⬝ᵥ x
def B (i : I) : M := Matrix.of fun j k =>
  (if j=k then (1:ℝ) else 0) +
  ((if j=i then 144 else 0)+(if k=i then 144 else 0)-46-
    (if j=i then (if k=i then 162 else 0) else 0))/513

theorem sym (i : I) : (B i)ᵀ = B i := by
  ext j k
  simp only [transpose_apply,B,of_apply]
  have h : (if k=j then (1:ℝ) else 0) = (if j=k then 1 else 0) := by simp [eq_comm]
  rw [h]
  by_cases a : j=i <;> by_cases b : k=i <;> simp [a,b]

def inc (s t : ℝ) := (144*t-46*s)/513
def bump (s t : ℝ) := (144*s-162*t)/513

theorem act (i j : I) (x : V) :
    (B i *ᵥ x) j = x j + inc (total x) (x i) +
      if j=i then bump (total x) (x i) else 0 := by
  simp only [mulVec,dotProduct,B,of_apply,inc,bump,total]
  by_cases e : j=i <;>
    simp only [e,ite_true,ite_false,add_mul,sub_mul,div_mul_eq_mul_div,
      ite_mul,zero_mul,one_mul,sum_add_distrib,sum_sub_distrib,← sum_div,
      sum_ite_eq,sum_ite_eq',mem_univ,← mul_sum] <;> ring

theorem total_act (i : I) (x : V) :
    total (B i *ᵥ x) = total x + 9*inc (total x) (x i) + bump (total x) (x i) := by
  unfold total
  simp only [act,total,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true,Nat.cast_ofNat]

theorem var (x : V) (i : I) :
    (total x - x i)^2 ≤ 8 * (energy x - x i ^2) := by
  have h := single_le_sum (f:=fun j => (8*x j-(total x-x i))^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,
    ← sum_mul] at h
  unfold energy dotProduct
  simp only [← pow_two]
  unfold total at *
  linarith

theorem psd (i : I) : (B i).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · show (B i)ᴴ = B i
    simpa using sym i
  intro x
  have eq : star x ⬝ᵥ B i *ᵥ x =
      energy x + total x * inc (total x) (x i) + x i * bump (total x) (x i) := by
    simp only [dotProduct,star_trivial,act,mul_add,sum_add_distrib,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,← sum_mul,total,energy]
  rw [eq]
  unfold inc bump
  linarith only [var x i,sq_nonneg (145*total x+639*x i),sq_nonneg (x i)]
end
end Nine
