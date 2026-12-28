import Products
namespace Nine
open Matrix
noncomputable section
def State (n : ℕ) (s t z : ℝ) : Prop :=
  ∀ (f : Fin n → I), Function.Injective f →
    ∀ x : V, total x = s → (∀ j, x (f j) = t) → energy x = z →
      9 < energy (prodB f *ᵥ x)

theorem advance {n : ℕ} {s t z s' t' z' : ℝ}
    (hs : s + 9*inc s t + bump s t = s')
    (ht : t + inc s t = t')
    (hz : z + 2296/3249*s*(t-s/9) = z')
    (h : State n s' t' z') : State (n+1) s t z := by
  intro f hf x xs xt xz
  rw [rec_prod,← mulVec_mulVec]
  apply h _ (hf.comp (Fin.succ_injective n)) (B (f 0) *ᵥ x)
  · rw [total_act,xs,xt,hs]
  · intro j
    have ne : f j.succ ≠ f 0 := fun eq => Fin.succ_ne_zero j (hf eq)
    rw [Function.comp_apply,act,ite_eq_right ne,add_zero,xt,xs,xt,ht]
  · rw [energy_act,xz,xs,xt,hz]

theorem final_step {s t z : ℝ} (hz : 9 < z) : State 0 s t z := by
  intro f _ x _ _ hx
  simpa [prodB,hx] using (show 9 < energy x by rwa [hx])

theorem orbit : State 9 9 1 9 := by
  refine advance (s':=(123/19)) (t':=(9/19)) (z':=(9)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(1485/361)) (t':=(85/3249)) (z':=(9238097/1172889)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(41285/20577)) (t':=(-62105/185193)) (z':=(2804577017/423412929)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(245225/1172889)) (t':=(-6432775/10556001)) (z':=(72208261233697/12381017456889)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(-83437775/66854673)) (t':=(-53430325/66854673)) (z':=(25649409148164617/4469547301936929)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(-998337875/423412929)) (t':=(-31265585875/34296447249)) (z':=(826152269115410275697/130694032655937740889)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(-680314305875/217210832577)) (t':=(-1869075888625/1954897493193)) (z':=(349312072585892854526617/47180545788793524460929)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(-44535548699375/12381017456889)) (t':=(-105148081799375/111429157112001)) (z':=(12071081863784710263127557697/1379606339410111448762024889)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  refine advance (s':=(-2674532960074375/705717995042673)) (t':=(-625241636798125/705717995042673)) (z':=(1682103551518265575667516109539/166012629509016744334363661643)) (by norm_num [inc,bump]) (by norm_num [inc]) (by norm_num) ?_
  exact final_step (by norm_num)
end
end Nine
