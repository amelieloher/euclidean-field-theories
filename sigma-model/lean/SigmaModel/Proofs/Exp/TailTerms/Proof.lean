module

public import SigmaModel.Proofs.Exp.TailTerms.Terms
public import SigmaModel.Proofs.Exp.TailTerms.Convergence

/-!
# TailTerms (L1636–L1640)

Use the absolute kernel pair envelope at any desired power of the inverse
strength, with the lower threshold for the block scale independent of that power.
-/

public section

namespace SigmaModel

namespace ExpTail

open Classical

private theorem absorb {X : StepData} {A : ℕ} {K D rate : ℝ}
    (h : X.IsLarge (A+3) K) (hK : 1 ≤ K) (_hD : 0 ≤ D) (hDK : D ≤ K)
    (hrate : 0 < rate) (hrateK : rate⁻¹ ≤ K) :
    D * X.b * (X.M:ℝ)^2 * Real.exp (-rate*X.M) ≤ K*X.eps^A := by
  have hb : 1 ≤ X.b := h.normal.strength
  have hbp : 0 < X.b := by linarith
  have hbig : 1 ≤ X.big := h.normal.big
  have hM : (X.M:ℝ) ≤ X.big := by unfold StepData.big; linarith [h.one_le_p]
  have hrecip : 1/K ≤ rate := by
    rw [one_div]
    simpa only [inv_inv] using
      (inv_le_inv₀ (show 0<K by linarith) (inv_pos.mpr hrate)).mpr hrateK
  have he : Real.exp (-rate*X.M) ≤ Real.exp (-(X.M:ℝ)/K) := by
    apply Real.exp_le_exp.mpr
    rw [one_div] at hrecip
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hrecip (Nat.cast_nonneg X.M)]
  have hp : (X.M:ℝ)^2 ≤ X.big^(A+3) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2).trans (pow_le_pow_right₀ hbig (by omega))
  have hbpow : X.b * X.b^A ≤ X.b^(A+3) := by
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ hb (by omega)
  have ht := h.tail
  have hbound : (D*X.b*(X.M:ℝ)^2*Real.exp (-rate*X.M))*X.b^A ≤ 1 := calc
    _ = D * (X.M:ℝ)^2 * (X.b*X.b^A) * Real.exp (-rate*X.M) := by ring
    _ ≤ K*X.big^(A+3)*X.b^(A+3)*Real.exp (-(X.M:ℝ)/K) := by gcongr
    _ ≤ 1 := ht
  have hroot : √X.b ≤ X.b := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have heps : X.b⁻¹ ≤ X.eps := (inv_le_inv₀ hbp (Real.sqrt_pos.2 hbp)).mpr hroot
  have hh : D*X.b*(X.M:ℝ)^2*Real.exp (-rate*X.M) ≤ (X.b⁻¹)^A := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact hbound
  exact hh.trans ((pow_le_pow_left₀ (by positivity) heps A).trans
    (le_mul_of_one_le_left (by unfold StepData.eps; positivity) hK))

private theorem small_angle {X : StepData} {A : ℕ} {K : ℝ}
    (h : X.IsLarge (A+3) K) (hK : 32 ≤ K) : 0 ≤ X.u' ∧ 8*X.u' ≤ 1 := by
  have hu : 0 ≤ X.u' := h.ratioU.1.le.trans h.ratioU.2.1
  refine ⟨hu,?_⟩
  have he : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hp₀ : 0 ≤ X.p := le_trans zero_le_one h.one_le_p
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hpow : X.p ≤ X.big^(A+3) :=
    hp.trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ h.normal.big (by omega : 1 ≤ A+3)))
  have hh : 32*X.eps*X.p ≤ 1 := calc
    _ ≤ K*X.big^(A+3)*X.eps := by
      rw [show 32*X.eps*X.p = 32*X.p*X.eps by ring]
      gcongr
    _ ≤ 1 := h.small
  nlinarith [h.ratioU.2.2,h.window.2]

end ExpTail

open ExpTail

theorem TailTerms.proof_of (hS : LargeStep.Stmt) : TailTerms.Stmt := by
  classical
  intro n Cl t hn hCl ht
  have hc := hCl.c_pos
  have hB := hCl.B_pos
  refine ⟨2, fun A => ?_⟩
  obtain ⟨P₀,hS⟩ := hS n (A+3) Cl hn
  refine ⟨0,P₀,fun L hL σ a => ?_⟩
  have hLp : (0:ℝ) < L := by exact_mod_cast (show 0<L by omega)
  let F : ℝ := 2*(20*(L:ℝ)+1)^2
  obtain ⟨C,R,hC,hR,hSite⟩ := site_pair_bound t (Cl.c/4) F ht (by positivity) (by positivity)
  let rate := Cl.c/(8000000*(5*(L:ℝ)))
  have hrate : 0 < rate := by dsimp [rate]; positivity
  let D := 8192*C*Cl.B^2*Real.exp (4*Cl.c)
  let K := max 32 (max R (max rate⁻¹ D))
  have hK : 32 ≤ K := le_max_left _ _
  have hKR : R ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKrate : rate⁻¹ ≤ K := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hKD : D ≤ K := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hK₁ : 1 ≤ K := by linarith
  refine ⟨1,le_rfl,fun W _ => ⟨1,le_rfl,fun Kc _ => ⟨K,hK₁,fun P hP => ?_⟩⟩⟩
  obtain ⟨H₀,hS⟩ := hS P hP L hL K hK₁
  refine ⟨H₀,fun H hH k hk X₀ hX₀ 𝕜 _ G G' _ _ X r δ κ hX hReg => ?_⟩
  cases hX
  obtain ⟨ε,form,cov,_,hO,_⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hLarge := hS H hH σ a W Kc k hk X.toStepData hX₀
  have hb : 0 ≤ X.b := by linarith [hLarge.normal.strength]
  have hM : X.M ≤ 2*X.M' := by exact_mod_cast hLarge.ratioM.2
  have hMR : R ≤ X.M' := hKR.trans hLarge.range.2
  have hside : X.g.side ≤ 5*L := by rcases hX₀.side with h | h <;> omega
  have hside' : (X.g.side:ℝ) ≤ 5*L := by exact_mod_cast hside
  let A₀ := Cl.B^2*Real.exp (4*Cl.c)*Real.exp (-rate*X.M)
  let a₀ (d : Displacements) := A₀*Real.exp (-(Cl.c/4)*pairLength d)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have ha₀ (d : Displacements) : 0 ≤ a₀ d := by dsimp [a₀]; positivity
  have hs₀ : Summable a₀ := (exp_pair_summable (show 0<Cl.c/4 by positivity)).mul_left _
  have hamper : pairAmplitude Cl.B Cl.c X.M X.g.side ≤ A₀ := by
    unfold pairAmplitude A₀
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsp : (0:ℝ)<X.g.side := by exact_mod_cast hg.side_pos
    have hrate' : rate ≤ Cl.c / (8000000*(X.g.side:ℝ)) := by
      dsimp [rate]
      exact div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr)
    rw [show -Cl.c*(X.M:ℝ)/(8000000*X.g.side) =
      -(Cl.c/(8000000*X.g.side))*X.M by ring]
    nlinarith [mul_le_mul_of_nonneg_right hrate' (Nat.cast_nonneg (α := ℝ) X.M)]
  have hIn (s : StepState n G G') (o : G') (P : Finset G') (e : EdgeOf G)
      (d : Displacements) : |inCoeff X s o P e d| ≤ a₀ d :=
    (inCoeff_abs X s o P hg hCl.c_pos hCl.B_pos.le hO.bounded e d).trans
      (mul_le_mul_of_nonneg_right hamper (Real.exp_pos _).le)
  have hOut (s : StepState n G G') (o : G') (P : Finset G') (e : EdgeOf G')
      (d : Displacements) : |outCoeff X s o P e d| ≤ a₀ d :=
    (outCoeff_abs X s o P hg hCl.c_pos hCl.B_pos.le hO.bounded e d).trans
      (mul_le_mul_of_nonneg_right hamper (Real.exp_pos _).le)
  have hangle := small_angle hLarge hK
  refine ⟨fun o P => 4096*X.b*(inBudget X a₀ o P+outBudget X a₀ o P),
    kind_bound X hg hReg.coarse r hReg.order hb hangle.1 hangle.2 a₀ ha₀ hs₀ hIn hOut, ?_⟩
  have hf (P : Finset G') : ((fineRoots X.g X.T X.T' P).card:ℝ) ≤ F*P.card := by
    have hblock := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hblock
    have hbox : (ObsEnergy.blockBox X.g.side).card = (4*X.g.side+1)^2 := by
      unfold ObsEnergy.blockBox
      have he := ObsLoads.card_lattice_box (2*X.g.side)
      rw [show 2*(2*X.g.side)+1 = 4*X.g.side+1 by omega] at he
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using he
    rw [hbox] at hblock
    have hbound := (fineRoots_card X.g X.T X.T' P).trans
      (Nat.mul_le_mul_right P.card (Nat.mul_le_mul_left 2
        (hblock.trans (Nat.pow_le_pow_left (by omega : 4*X.g.side+1 ≤ 20*L+1) 2))))
    dsimp [F]
    exact_mod_cast hbound
  have hf' (P : Finset G') : ((P ×ˢ (Finset.univ : Finset (Fin 2))).card:ℝ) ≤ F*P.card := by
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
    dsimp [F]
    have hF : (1:ℝ) ≤ (20*(L:ℝ)+1)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hF) (Nat.cast_nonneg (α := ℝ) P.card)]
  have hsiteIn := hSite G' (EdgeOf G) X.T' X.g hg.side_pos
    (fineRoots X.g X.T X.T') (fun e => X.T.blockOf X.g X.T' e.1)
    (fineRoots_mem X.g X.T X.T' hg hReg.coarse) hf (inKey X)
    (fun e d => pathKey_root X.T (X.T.blockOf X.g X.T') e d)
    (fine_pathKey_conn X.g X.T X.T' hg hReg.coarse) (pathKey_card X.T _)
    X.M X.M' hLarge.ratioM.1 hM hMR A₀ hA₀
  have hsiteOut := hSite G' (EdgeOf G') X.T' X.g hg.side_pos
    (fun P => P ×ˢ Finset.univ) Prod.fst (by simp) hf' (outKey X)
    (fun e d => pathKey_root X.T' id e d) (coarse_pathKey_conn X.T')
    (pathKey_card X.T' id) X.M X.M' hLarge.ratioM.1 hM hMR A₀ hA₀
  intro y Y hy
  have hy' (p : G' × Finset G') (hp : p ∈ Y) :
      y ∈ wide X.g X.T' X.M 20 (insert p.1 p.2) := by
    simpa [StepOn.supp,StepLabel.IsMark,StepOn.place] using hy p hp
  have hi := hsiteIn y Y hy'
  have ho := hsiteOut y Y hy'
  simp [StepOn.supp,StepLabel.IsMark,StepOn.place]
  change ∑ p ∈ Y, Real.exp (t*X.T'.load X.M' (wide X.g X.T' X.M 20 (insert p.1 p.2))) *
    (4096*X.b*(inBudget X a₀ p.1 p.2+outBudget X a₀ p.1 p.2)) ≤ K*X.eps^A
  have he : (∑ p ∈ Y, Real.exp (t*X.T'.load X.M' (wide X.g X.T' X.M 20 (insert p.1 p.2))) *
      (4096*X.b*(inBudget X a₀ p.1 p.2+outBudget X a₀ p.1 p.2))) =
      4096*X.b*((∑ p ∈ Y, Real.exp
        (t*X.T'.load X.M' (wide X.g X.T' X.M 20 (insert p.1 p.2))) *
          inBudget X a₀ p.1 p.2) + (∑ p ∈ Y, Real.exp
        (t*X.T'.load X.M' (wide X.g X.T' X.M 20 (insert p.1 p.2))) *
          outBudget X a₀ p.1 p.2)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hi ho)
    (show 0 ≤ 4096*X.b by positivity)
  refine hh.trans ?_
  dsimp [A₀] at *
  calc
    _ = D*X.b*(X.M:ℝ)^2*Real.exp (-rate*X.M) := by dsimp [D]; ring
    _ ≤ _ := absorb hLarge hK₁ (by dsimp [D]; positivity) hKD hrate hKrate

end SigmaModel

