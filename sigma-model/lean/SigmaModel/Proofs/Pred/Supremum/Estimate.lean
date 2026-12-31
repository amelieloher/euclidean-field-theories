module
public import SigmaModel.Proofs.Pred.Supremum.Data
public import SigmaModel.Proofs.Pred.Supremum.Green
public import SigmaModel.Proofs.Pred.Supremum.Representation

/-! Uniform supremum and gradient estimates, P2:L2428–2433. -/

public section
namespace SigmaModel.PredSup
noncomputable section
open SigmaModel.Pred

structure EstimateInput (L : ℕ) (χ : Lattice → ℝ) (A U D R : ℝ)
    (Q : Lattice → Lattice → ℝ) (J : Edge → Edge → ℝ) (G u f : Lattice → ℝ)
    (v : Edge → ℝ) (f₂ fSup v₂ vSup : ℝ) : Prop where
  side : 2 ≤ L
  weight_pos : ∀ x, 0 < χ x
  A_pos : 0 < A
  U_pos : 0 < U
  D_nonneg : 0 ≤ D
  R_nonneg : 0 ≤ R
  f₂_nonneg : 0 ≤ f₂
  fSup_nonneg : 0 ≤ fSup
  v₂_nonneg : 0 ≤ v₂
  vSup_nonneg : 0 ≤ vSup
  energyU : let M := L*f₂+v₂+(L:ℝ)^2*fSup+L*vSup
    WeightedData id χ u (U*M*L) (U*M*L)
  energyGrad : let M := L*f₂+v₂+(L:ℝ)^2*fSup+L*vSup
    WeightedData Prod.fst χ (grad u) (U*M) (U*M)
  dataF : WeightedData id χ f f₂ fSup
  dataV : WeightedData Prod.fst χ v v₂ vSup
  Qrow : RowMass (conjugate χ id id Q) (D/(L:ℝ)^2)
  Qcol : RowMass (kerT (conjugate χ id id Q)) (D/(L:ℝ)^2)
  Jrow : RowMass (conjugate χ Prod.fst Prod.fst J) (R/L)
  Jcol : RowMass (kerT (conjugate χ Prod.fst Prod.fst J)) (R/L)
  green : GreenRows L A χ G
  small₁ : (A*R)*Real.log (2*L)/L ≤ 1/2
  small₂ : (A*R)*Real.sqrt (Real.log (2*L))/L ≤ 1
  repr : let f₀ := residual L Q u f
    let w := action J (grad u)
    let right := kerMul (convKer G) (kerT difference)
    (∀ x, u x = action (convKer G) f₀ x + action right v x - action right w x) ∧
    ∀ e, grad u e = action (kerMul difference (convKer G)) f₀ e +
      action (kerMul difference right) v e - action (kerMul difference right) w e

@[expose] def supConstant (A U D : ℝ) : ℝ := A*(4*(1+(1+D)*U)) + A + U

@[expose] def gradConstant (A U D : ℝ) : ℝ := 2*A*(1+(1+D)*supConstant A U D)

theorem uniform_estimate {L : ℕ} {χ : Lattice → ℝ} {A U D R : ℝ}
    {Q : Lattice → Lattice → ℝ} {J : Edge → Edge → ℝ} {G u f : Lattice → ℝ}
    {v : Edge → ℝ} {f₂ fSup v₂ vSup : ℝ}
    (h : EstimateInput L χ A U D R Q J G u f v f₂ fSup v₂ vSup) :
    let M := L*f₂+v₂+(L:ℝ)^2*fSup+L*vSup
    (∀ x, |χ x*u x| ≤ supConstant A U D*M) ∧
    (v=0 → ∀ e, |χ e.1*grad u e| ≤ gradConstant A U D*M/L) := by
  let M := L*f₂+v₂+(L:ℝ)^2*fSup+L*vSup
  let f₀ := residual L Q u f
  let w := action J (grad u)
  let P := 4*(1+(1+D)*U)
  let C := supConstant A U D
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by decide) h.side)
  have hA := h.A_pos
  have hU := h.U_pos
  have hD := h.D_nonneg
  have hR := h.R_nonneg
  have hf₂ := h.f₂_nonneg
  have hfSup := h.fSup_nonneg
  have hv₂ := h.v₂_nonneg
  have hvSup := h.vSup_nonneg
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C, supConstant]; positivity
  have hm₁ : 0 ≤ (L:ℝ)*f₂ := by positivity
  have hm₂ : 0 ≤ (L:ℝ)^2*fSup := by positivity
  have hm₃ : 0 ≤ (L:ℝ)*vSup := by positivity
  have hMf : L*f₂ ≤ M := by dsimp [M]; linarith
  have hMfs : (L:ℝ)^2*fSup ≤ M := by dsimp [M]; linarith
  have hMv : L*vSup ≤ M := by dsimp [M]; linarith
  have hQ := weighted_data_action h.weight_pos (by positivity : 0 ≤ D/(L:ℝ)^2)
    (by positivity : 0 ≤ U*M*L) h.Qrow h.Qcol h.energyU
  have hw := weighted_data_action h.weight_pos (by positivity : 0 ≤ R/(L:ℝ))
    (by positivity : 0 ≤ U*M) h.Jrow h.Jcol h.energyGrad
  have hu₀ := weighted_data_scale h.energyU (((L:ℝ)^2)⁻¹)
  have huf := weighted_data_add hf₂ (by positivity : 0 ≤ |((L:ℝ)^2)⁻¹| *(U*M*L))
    h.dataF hu₀
  have hdata := weighted_data_add (by positivity :
      0 ≤ 2*(f₂+|((L:ℝ)^2)⁻¹| *(U*M*L)))
    (by positivity : 0 ≤ (D/(L:ℝ)^2)*(U*M*L)) huf (weighted_data_neg hQ)
  have hdata' : WeightedData id χ f₀ (P*M/L)
      (fSup + |((L:ℝ)^2)⁻¹| *(U*M*L) + (D/(L:ℝ)^2)*(U*M*L)) := by
    apply weighted_data_mono (h := hdata) (by positivity)
    · dsimp [P]
      rw [abs_of_nonneg (by positivity : 0 ≤ ((L:ℝ)^2)⁻¹)]
      apply (le_div_iff₀ hL).2
      have hu : ((L:ℝ)^2)⁻¹*(U*M*L) = U*M/L := by field_simp
      have hq : D/(L:ℝ)^2*(U*M*L) = D*U*M/L := by field_simp
      rw [hu, hq]
      field_simp
      nlinarith [mul_nonneg hD (mul_nonneg hU.le hM)]
    · exact le_rfl
  have hs (x : Lattice) : |χ x*u x| ≤ C*M := by
    have hgf := weighted_action_cauchy h.weight_pos (by positivity : 0 ≤ P*M/L)
      hdata' (by positivity : 0 ≤ A*(L:ℝ)) x (h.green.base₂ x).1 (h.green.base₂ x).2
    have hgv := weighted_action_sup h.weight_pos hvSup h.green.right₁ h.dataV.2.2 x
    have hlog : 0 ≤ Real.log (2*L) := Real.log_nonneg (by
      have hL₂ : (2:ℝ) ≤ L := by exact_mod_cast h.side
      linarith)
    have hgw := weighted_action_cauchy h.weight_pos (by positivity : 0 ≤ (R/L)*(U*M))
      hw (by positivity : 0 ≤ A*Real.sqrt (Real.log (2*L))) x
      (h.green.right₂ x).1 (h.green.right₂ x).2
    have hgw' : A*Real.sqrt (Real.log (2*L))*(R/L*(U*M)) ≤ U*M := by
      calc
        _ = ((A*R)*Real.sqrt (Real.log (2*L))/L)*(U*M) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h.small₂ (by positivity : 0≤U*M)
    rw [h.repr.1 x, mul_sub, mul_add]
    have hgf' : A*(L:ℝ)*(P*M/L) = A*P*M := by field_simp
    calc
      _ ≤ |χ x*action (convKer G) f₀ x| +
          |χ x*action (kerMul (convKer G) (kerT difference)) v x| +
          |χ x*action (kerMul (convKer G) (kerT difference)) w x| := by
        have hh := abs_sub_le (χ x*action (convKer G) f₀ x+
          χ x*action (kerMul (convKer G) (kerT difference)) v x) 0
          (χ x*action (kerMul (convKer G) (kerT difference)) w x)
        rw [sub_zero, zero_sub, abs_neg] at hh
        exact hh.trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ A*P*M + A*M + U*M := by
        rw [hgf'] at hgf
        have hv' : A*(L:ℝ)*vSup ≤ A*M := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hMv hA.le
        exact add_le_add (add_le_add hgf (hgv.trans hv')) (hgw.trans hgw')
      _ = C*M := by dsimp [C, supConstant, P]; ring
  refine ⟨hs, fun hv => ?_⟩
  have hQsup (x : Lattice) := weighted_action_sup h.weight_pos (by positivity : 0 ≤ C*M)
    h.Qrow hs x
  have hf₀sup (x : Lattice) : |χ x*f₀ x| ≤ (1+(1+D)*C)*M/(L:ℝ)^2 := by
    have hfS : fSup ≤ M/(L:ℝ)^2 := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hUscale (x : Lattice) : |χ x*(((L:ℝ)^2)⁻¹*u x)| ≤
        ((L:ℝ)^2)⁻¹*(C*M) := by
      rw [show χ x*(((L:ℝ)^2)⁻¹*u x) = ((L:ℝ)^2)⁻¹*(χ x*u x) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((L:ℝ)^2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hs x) (by positivity)
    unfold f₀ residual
    rw [mul_sub, mul_add]
    calc
      _ ≤ |χ x*f x| +|χ x*(((L:ℝ)^2)⁻¹*u x)| +|χ x*action Q u x| := by
        have := abs_sub_le (χ x*f x+χ x*(((L:ℝ)^2)⁻¹*u x)) 0 (χ x*action Q u x)
        simp only [sub_zero, zero_sub, abs_neg] at this
        linarith [abs_add_le (χ x*f x) (χ x*(((L:ℝ)^2)⁻¹*u x))]
      _ ≤ _ := by
        calc
          _ ≤ M/(L:ℝ)^2 + ((L:ℝ)^2)⁻¹*(C*M) + (D/(L:ℝ)^2)*(C*M) :=
            add_le_add (add_le_add ((h.dataF.2.2 x).trans hfS) (hUscale x)) (hQsup x)
          _ = _ := by ring
  have hgradEst : ∀ e : Edge, |χ e.1*grad u e| ≤ 2*(A*(1+(1+D)*C)*M/L) := by
    apply absorb_sup (f := fun e : Edge => χ e.1*grad u e) (b := (1/2:ℝ))
      (m := A*(1+(1+D)*C)*M/L) (S₀ := U*M) (by norm_num) h.energyGrad.2.2
    intro S hS hgrad e
    have hj := weighted_action_sup h.weight_pos hS h.Jrow hgrad
    have hgl := weighted_action_sup h.weight_pos (by positivity :
      0 ≤ (1+(1+D)*C)*M/(L:ℝ)^2) h.green.left₁ hf₀sup e
    have hgb := weighted_action_sup h.weight_pos (by positivity : 0 ≤ R/L*S)
      h.green.both₁ hj e
    have hvzero : action (kerMul difference (kerMul (convKer G) (kerT difference))) v e = 0 := by
      simp [hv, action]
    rw [h.repr.2 e, hvzero, add_zero, mul_sub]
    calc
      _ ≤ |χ e.1*action (kerMul difference (convKer G)) f₀ e| +
          |χ e.1*action (kerMul difference (kerMul (convKer G) (kerT difference))) w e| := by
        have hh := abs_sub_le (χ e.1*action (kerMul difference (convKer G)) f₀ e) 0
          (χ e.1*action (kerMul difference (kerMul (convKer G) (kerT difference))) w e)
        simpa only [sub_zero, zero_sub, abs_neg] using hh
      _ ≤ _ := by
        have hb' : A*Real.log (2*L)*(R/L*S) ≤ 1/2*S := by
          rw [show A*Real.log (2*L)*(R/L*S) = ((A*R)*Real.log (2*L)/L)*S by ring]
          exact mul_le_mul_of_nonneg_right h.small₁ hS
        have hl' : A*(L:ℝ)*((1+(1+D)*C)*M/(L:ℝ)^2) =
            A*(1+(1+D)*C)*M/L := by field_simp
        rw [hl'] at hgl
        linarith [hgb.trans hb']
  
  intro e
  exact (hgradEst e).trans_eq (by dsimp [gradConstant, C]; ring)

end
end SigmaModel.PredSup



