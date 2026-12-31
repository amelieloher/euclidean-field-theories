module

public import SigmaModel.Statements.Gap.Summation

/-!
# Finite scalar assembly for P2:L6256–6264 and L6318–6327.
The input recurrences use the paper's normalized costs, with positivity and
finiteness checked before conversion from extended real costs.
-/

@[expose] public section

namespace SigmaModel

/-- A uniform comparison constant can be enlarged after the other local
estimates, without altering the clock buffer or the multipliers. -/
theorem gapScaleControl_mono {n L J : ℕ} {B B' H β : ℝ} {b G : ℕ → ℝ}
    (hB : 0 < B) (hBB : B ≤ B') (hH : 0 < H)
    (h : GapScaleControl n L J B H β b G) : GapScaleControl n L J B' H β b G := by
  obtain ⟨⟨D₀,hD₀,hD₀B,hJ⟩,hb₀,hG₀,hbJ,hbg,hr⟩ := h
  refine ⟨⟨D₀,hD₀,hD₀B.trans hBB,hJ⟩,hb₀,hG₀,
    hbJ.trans (add_le_add le_rfl hBB),?_,?_⟩
  · intro i hi
    obtain ⟨hb,hG,hlog⟩ := hbg i hi
    exact ⟨hb,hG,hlog.trans hBB⟩
  · intro l i hl hi
    obtain ⟨hlower,hupper⟩ := hr l i hl hi
    have hbl : 0 < b l := hH.trans_le (hbg l (hl.trans hi)).1
    have hbi : 0 < b i := hH.trans_le (hbg i hi).1
    have hz : 0 ≤ (L:ℝ)^(2*(i-l))*(b i/b l) := by positivity
    exact ⟨(div_le_div_of_nonneg_left hz hB hBB).trans hlower,
      hupper.trans (mul_le_mul_of_nonneg_right hBB hz)⟩

/-- The higher-component terminal sum, once the normalized gradient costs
have been bounded by the microscopic energy. -/
theorem gapHigherSumFinish (J : ℕ) (E C B K V : ℝ) (b G p loss : ℕ → ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hb : ∀ i ≤ J, 0 < b i) (hG : ∀ i ≤ J, 0 ≤ G i)
    (hp : ∀ i ≤ J, p i ≤ C*E)
    (hloss : ∀ i < J, loss i ≤ B*(G i/b i)*p i)
    (hV : V ≤ B*E/b 0 + (∑ i ∈ Finset.range J, loss i) + K*G J*p J) :
    V ≤ E*(B/b 0 + B*C*(∑ i ∈ Finset.range J, G i/b i) + K*C*G J) := by
  have hs : (∑ i ∈ Finset.range J, loss i) ≤
      (B*C*E)*(∑ i ∈ Finset.range J, G i/b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiJ := Finset.mem_range.mp hi
    have hnon := mul_nonneg hB (div_nonneg (hG i hiJ.le) (hb i hiJ.le).le)
    calc
      loss i ≤ B*(G i/b i)*p i := hloss i hiJ
      _ ≤ B*(G i/b i)*(C*E) := mul_le_mul_of_nonneg_left (hp i hiJ.le) hnon
      _ = _ := by ring
  have ht : K*G J*p J ≤ K*G J*(C*E) :=
    mul_le_mul_of_nonneg_left (hp J le_rfl) (mul_nonneg hK (hG J le_rfl))
  calc
    V ≤ B*E/b 0 + (B*C*E)*(∑ i ∈ Finset.range J, G i/b i) + K*G J*(C*E) :=
      hV.trans (add_le_add (add_le_add le_rfl hs) ht)
    _ = _ := by ring

/-- The full removal cost must enter the variance loss, rather than its
exponentially discounted version. P2:L6318–6327. -/
theorem gapThreeSumFinish (J : ℕ) (E C B K η V : ℝ) (b G p q loss : ℕ → ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hb : ∀ i ≤ J, 1 ≤ b i) (hG : ∀ i ≤ J, 0 ≤ G i)
    (hp : ∀ i ≤ J, p i ≤ C*E) (hq : ∀ i ≤ J, q i ≤ C*E)
    (hloss : ∀ i < J,
      loss i ≤ B*G i*(p i/b i + Real.exp (3*η*b i)*q i))
    (hV : V ≤ B*E/b 0 + (∑ i ∈ Finset.range J, loss i) +
      K*G J*Real.exp (3*η*b J)*q J) :
    V ≤ E*(B/b 0 + (2*B+K)*C*
      (∑ i ∈ Finset.range (J+1), G i*Real.exp (3*η*b i))) := by
  let w := fun i => G i*Real.exp (3*η*b i)
  have hw : ∀ i ≤ J, 0 ≤ w i := fun i hi => mul_nonneg (hG i hi) (Real.exp_pos _).le
  have hs : (∑ i ∈ Finset.range J, loss i) ≤
      (2*B*C*E)*(∑ i ∈ Finset.range J, w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiJ := (Finset.mem_range.mp hi).le
    have hbpos : 0 < b i := lt_of_lt_of_le (by norm_num) (hb i hiJ)
    have hexp : 1 ≤ Real.exp (3*η*b i) := Real.one_le_exp (by positivity)
    have hp' : p i/b i ≤ C*E := by
      apply (div_le_iff₀ hbpos).2
      exact (hp i hiJ).trans (by nlinarith [mul_nonneg hC hE, hb i hiJ])
    have hq' := mul_le_mul_of_nonneg_left (hq i hiJ) (Real.exp_pos (3*η*b i)).le
    have hCE := mul_nonneg hC hE
    have hsum : p i/b i + Real.exp (3*η*b i)*q i ≤
        2*(C*E)*Real.exp (3*η*b i) := by
      have hle := mul_le_mul_of_nonneg_left hexp hCE
      nlinarith only [hp',hq',hle]
    calc
      loss i ≤ B*G i*(p i/b i + Real.exp (3*η*b i)*q i) :=
        hloss i (Finset.mem_range.mp hi)
      _ ≤ B*G i*(2*(C*E)*Real.exp (3*η*b i)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hB (hG i hiJ))
      _ = _ := by dsimp [w]; ring
  have ht : K*w J*q J ≤ K*w J*(C*E) :=
    mul_le_mul_of_nonneg_left (hq J le_rfl) (mul_nonneg hK (hw J le_rfl))
  have hs0 : 0 ≤ ∑ i ∈ Finset.range J, w i :=
    Finset.sum_nonneg fun i hi => hw i (Finset.mem_range.mp hi).le
  change V ≤ E*(B/b 0 + (2*B+K)*C*(∑ i ∈ Finset.range (J+1), w i))
  rw [Finset.sum_range_succ]
  have hV' : V ≤ B*E/b 0 + (∑ i ∈ Finset.range J, loss i) + K*w J*q J := by
    simpa only [w, mul_assoc] using hV
  have hfinal := hV'.trans (add_le_add (add_le_add le_rfl hs) ht)
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hK hC) hE) hs0
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*B) hC) hE)
    (hw J le_rfl)
  refine hfinal.trans ?_
  calc
    _ ≤ _ + (K*C*E*(∑ i ∈ Finset.range J, w i) + 2*B*C*E*w J) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

/-- Apply the uniform recurrence and scale estimates before choosing the
terminal constant. This is the scalar assembly of P2:L6256–6264. -/
theorem assembleGapHigherScalar
    (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (normalize : GapNormalizeHigher.Stmt) (iterate : GapHigherRecurrence.Stmt) :
    ∀ n L : ℕ, 4 ≤ n → 2 ≤ L → ∀ B c : ℝ, 1 ≤ B → 0 < c →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ H ≥ H₀, ∀ K > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ β ≥ H, ∀ J b G, GapScaleControl n L J B H β b G →
      ∀ E : ℝ, 0 ≤ E → ∀ P R loss : ℕ → ℝ, ∀ V : ℝ,
        (∀ i ≤ J, 0 ≤ P i) → P 0 ≤ B*E →
        (∀ i < J, P (i+1) ≤ G (i+1)/G i*P i + B*Real.exp (-c*b i)*R i) →
        (∀ i < J, R i ≤ B*P i/b i) →
        (∀ i < J, loss i ≤ B*(P i/b i+R i)) →
        V ≤ B*E/β + (∑ i ∈ Finset.range J, loss i) + K*P J →
        V ≤ C*tBeta n β*E := by
  intro n L hn hL B c hB hc
  obtain ⟨D,H₁,hD,hH₁,hsum⟩ := sums n L (by omega) hL B c hB hc
  obtain ⟨B',hB',hnorm⟩ := normalize n L hn hL B D c hB hD.le hc
  let B'' := max B' D
  obtain ⟨C₁,hC₁,hiter⟩ := iterate B'' (hB'.trans (le_max_left _ _))
  obtain ⟨H₂,hH₂,hterm⟩ := terminal n L (by omega) hL B hB
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH K hK
  have hH₁' := (le_max_left H₁ H₂).trans hH
  have hH₂' := (le_max_right H₁ H₂).trans hH
  have hHpos : 1 ≤ H := hH₁.trans hH₁'
  obtain ⟨C₂,hC₂,hscale⟩ := hterm H hH₂'
  let Bv := B*(1+B)
  have hBv : B ≤ Bv := by dsimp [Bv]; nlinarith
  refine ⟨C₂*(Bv+Bv*C₁*D+K*C₁),by positivity,?_⟩
  intro β hβ J b G hscale' E hE P R loss V hP hP₀ hrec hrem hloss hV
  obtain ⟨hinc,he,hs⟩ := hsum H hH₁' β hβ J b G hscale'
  obtain ⟨hGJ,_,hbs⟩ := hscale β hβ J b G hscale'
  obtain ⟨hp₀,hpn,hp⟩ := hnorm H hHpos β hβ J b G hscale' hinc E hE
    P R hP hP₀ hrec hrem
  let p := fun i => P i/G i
  have hb : ∀ i ≤ J, 0 < b i := fun i hi =>
    (lt_of_lt_of_le (by norm_num) hHpos).trans_le (hscale'.2.2.2.2.1 i hi).1
  have hG : ∀ i ≤ J, 0 < G i := fun i hi => (hscale'.2.2.2.2.1 i hi).2.1
  have hsum' : (∑ i ∈ Finset.range J, Real.exp (-c*b i)) ≤ B'' := by
    rw [Finset.sum_range_succ] at he
    have he' : Real.exp (-c*H) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hz : (∑ i ∈ Finset.range J, Real.exp (-c*b i)) ≤ D*Real.exp (-c*H) :=
      le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) he
    exact hz.trans ((mul_le_mul_of_nonneg_left he' hD.le).trans
      (by simp [B'']))
  have hpbound : ∀ i ≤ J, p i ≤ C₁*E := by
    apply hiter J E hE p (fun i => Real.exp (-c*b i)) hpn
      (fun i _ => (Real.exp_pos _).le) hsum'
    · exact hp₀.trans (mul_le_mul_of_nonneg_right (le_max_left B' D) hE)
    · intro i hi
      refine (hp i hi).trans (mul_le_mul_of_nonneg_right ?_ (hpn i hi.le))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_max_left B' D) (Real.exp_pos _).le)
  have hread : ∀ i ≤ J, G i*p i = P i := by
    intro i hi
    dsimp [p]
    field_simp [(hG i hi).ne']
  have hloss' : ∀ i < J, loss i ≤ Bv*(G i/b i)*p i := by
    intro i hi
    calc
      loss i ≤ B*(P i/b i+R i) := hloss i hi
      _ ≤ B*(P i/b i+B*P i/b i) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hrem i hi)) (by linarith)
      _ = _ := by rw [← hread i hi.le]; dsimp [Bv]; ring
  have hb₀ : b 0 = β := hscale'.2.1
  have hβpos : 0 < β := hb₀ ▸ hb 0 (Nat.zero_le _)
  have hV' : V ≤ Bv*E/b 0 + (∑ i ∈ Finset.range J, loss i) + K*G J*p J := by
    have hPJ : K*G J*p J = K*P J := by
      rw [mul_assoc K (G J) (p J), hread J le_rfl]
    rw [hb₀, hPJ]
    exact hV.trans (add_le_add (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBv hE) hβpos.le) le_rfl) le_rfl)
  have hf := gapHigherSumFinish J E C₁ Bv K V b G p loss
    (by dsimp [Bv]; positivity) hK.le hb (fun i hi => (hG i hi).le)
    hpbound hloss' hV'
  rw [hb₀] at hf
  have hβi : 0 ≤ β⁻¹ := by positivity
  have hLβ : 0 ≤ (L:ℝ)^(2*J)/β := by positivity
  have ht₁ : β⁻¹ ≤ C₂*tBeta n β := (le_add_of_nonneg_right hLβ).trans hbs
  have ht₂ : (L:ℝ)^(2*J)/β ≤ C₂*tBeta n β :=
    (le_add_of_nonneg_left hβi).trans hbs
  have ht₃ : (∑ i ∈ Finset.range J, G i/b i) ≤ D*(C₂*tBeta n β) := by
    refine hs.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht₂ hD.le
  have hBvp : 0 ≤ Bv := by dsimp [Bv]; positivity
  calc
    V ≤ E*(Bv/β+Bv*C₁*(∑ i ∈ Finset.range J, G i/b i)+K*C₁*G J) := hf
    _ ≤ E*(Bv*(C₂*tBeta n β)+Bv*C₁*(D*(C₂*tBeta n β))+
        K*C₁*(C₂*tBeta n β)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht₁ hBvp)
          (mul_le_mul_of_nonneg_left ht₃ (mul_nonneg hBvp hC₁.le)))
          (mul_le_mul_of_nonneg_left hGJ (mul_nonneg hK.le hC₁.le))) hE
    _ = _ := by ring

/-- Scalar assembly of the three-component recurrence after reading the raw
costs from the local estimates. P2:L6266–6328. The recurrence and absorption
constants are selected before H, and the last-grid constant K after H. -/
theorem assembleGapThreeScalar
    (sums : GapScaleSums.Stmt) (terminal : GapTerminalScale.Stmt)
    (insertion : GapInsertionProduct.Stmt) (weighted : GapThreeWeightedSum.Stmt)
    (normalize : GapNormalizeThree.Stmt) (absorb : GapCostAbsorb.Stmt) :
    ∀ L : ℕ, 10 ≤ L → ∀ B η c ρ : ℝ, 1 ≤ B →
      0 < η → η < min (c/10) (1/10) →
      0 < ρ → 2*(L:ℝ)^(-2+η/Real.pi) < ρ → ρ < 1 →
      ∀ k : ℕ, 1 ≤ k →
      ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ H ≥ H₀, ∀ K > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ β ≥ H, ∀ J b G, GapScaleControl 3 L J B H β b G →
      ∀ E : ℝ, 0 ≤ E → ∀ P R Q I U loss : ℕ → ℝ, ∀ V : ℝ,
      (∀ i ≤ J, 0 ≤ P i ∧ 0 ≤ Q i ∧ 0 ≤ I i) →
      (∀ i < J, 0 ≤ R i) →
      P 0 ≤ B*E → I 0 ≤ B*Real.exp ((4*Real.pi+η)*β)*E →
      (∀ i < J, P (i+1) ≤ G (i+1)/G i*P i + B*Real.exp (-c*b i)*R i) →
      (∀ i < J, R i ≤ B*Q i) →
      (∀ i < J, U i = P i+Real.exp (-c*b i)*R i) →
      (∀ i < J, I (i+1) ≤ (2/(L:ℝ)^2)*I i +
        B*Real.exp ((4*Real.pi+η)*b i)*U i) →
      (∀ i ≤ J, Q i ≤ B*Real.exp (η*b i)*
        ((∑ l ∈ Finset.Ico (i-k) i, U l) + if i < k then E else
          P (i-k)+Real.exp (-4*Real.pi*b (i-k))*I (i-k))) →
      (∀ i < J, loss i ≤ B*(P i/b i+R i)) →
      V ≤ B*E/β+(∑ i ∈ Finset.range J, loss i)+K*Q J →
      V ≤ C*tBeta 3 β*E := by
  intro L hL B η c ρ hB hη hηc hρ hρL hρ₁ k hk
  have hcη : 0 < c-3*η := by
    have := hηc.trans_le (min_le_left (c/10) (1/10))
    linarith
  have hη₁ := hηc.trans_le (min_le_right (c/10) (1/10))
  have hηπ : 3*η < 4*Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨D,H₁,hD,hH₁,hsums⟩ := sums 3 L (by omega) (by omega) B (c-3*η) hB hcη
  obtain ⟨B',hB',hnorm⟩ := normalize L hL B D η c hB hD.le hη hηc k hk
  obtain ⟨Cprod,H₂,hCprod,hH₂,hprod⟩ := insertion L hL B η ρ hB hη hη₁ hρL hρ₁
  let Babs := max B' (max D Cprod)
  have hBabs : 1 ≤ Babs := hB'.trans (le_max_left _ _)
  obtain ⟨Cabs,H₃,hCabs,hH₃,habs⟩ := absorb Babs ρ (c-3*η) hBabs hρ hρ₁ hcη k hk
  obtain ⟨H₄,hH₄,hweight⟩ := weighted L hL B η hB hη hηπ
  obtain ⟨H₅,hH₅,hterminal⟩ := terminal 3 L (by omega) (by omega) B hB
  let H₀ := max H₁ (max H₂ (max H₃ (max H₄ H₅)))
  refine ⟨H₀,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH K hK
  have hHparts : H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧ H₄ ≤ H ∧ H₅ ≤ H := by
    simpa only [H₀,max_le_iff] using hH
  obtain ⟨hH₁',hH₂',hH₃',hH₄',hH₅'⟩ := hHparts
  have hHpos : 1 ≤ H := hH₁.trans hH₁'
  obtain ⟨Cw,hCw,hws⟩ := hweight H hH₄'
  obtain ⟨Ct,hCt,hts⟩ := hterminal H hH₅'
  let Bv := B*(1+B)
  have hBv : B ≤ Bv := by dsimp [Bv]; nlinarith
  have hBv₂ : B*B ≤ Bv := by dsimp [Bv]; nlinarith
  have hBvp : 0 ≤ Bv := by dsimp [Bv]; positivity
  refine ⟨Ct*(Bv+(2*Bv+K)*Cabs*Cw),by positivity,?_⟩
  intro β hβ J b G hscale E hE P R Q I U loss V hnon hR hP₀ hI₀ hp hr hu hj hq hl hV
  obtain ⟨hinc,hsum,_⟩ := hsums H hH₁' β hβ J b G hscale
  obtain ⟨hnon',hu',hp₀',hj₀',hp',hu'',hj',hq'⟩ :=
    hnorm H hHpos β hβ J b G hscale hinc E hE P R Q I U hnon hR hP₀ hI₀ hp hr hu hj hq
  let p := fun i => P i/G i
  let j := fun i => Real.exp (-(4*Real.pi+2*η)*b i)*I i/G i
  let q := fun i => Real.exp (-3*η*b i)*Q i/G i
  let u := fun i => U i/G i
  let a := gapInsertionFactor L η b G
  have hB'abs : B' ≤ Babs := le_max_left _ _
  have hDabs : D ≤ Babs := (le_max_left D Cprod).trans (le_max_right _ _)
  have hPabs : Cprod ≤ Babs := (le_max_right D Cprod).trans (le_max_right _ _)
  have hbound := habs H hH₃' J E hE b p j q u a
    (fun i hi => ⟨(hscale.2.2.2.2.1 i hi).1,hnon' i hi⟩) hu'
    (hsum.trans (mul_le_mul_of_nonneg_right hDabs (Real.exp_pos _).le))
    (fun l t hlt ht => (hprod H hH₂' β hβ J b G hscale l t hlt ht).trans
      (mul_le_mul_of_nonneg_right hPabs (by positivity)))
    (hp₀'.trans (mul_le_mul_of_nonneg_right hB'abs hE))
    (hj₀'.trans (mul_le_mul_of_nonneg_right hB'abs hE))
    (fun i hi => (hp' i hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB'abs (Real.exp_pos _).le)
        (hnon' i hi.le).2.2)))
    (fun i hi => (hu'' i hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB'abs (Real.exp_pos _).le)
        (hnon' i hi.le).2.2)))
    (fun i hi => (hj' i hi).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hB'abs (hu' i hi).1)))
    (fun i hi => (hq' i hi).trans (mul_le_mul_of_nonneg_right hB'abs
      (add_nonneg (add_nonneg (add_nonneg hE (hnon' (i-k) (by omega)).1)
        (hnon' (i-k) (by omega)).2.1)
        (Finset.sum_nonneg fun l hl => (hu' l (by
          have := (Finset.mem_Ico.mp hl).2
          omega)).1))))
  have hG : ∀ i ≤ J, 0 < G i := fun i hi => (hscale.2.2.2.2.1 i hi).2.1
  have hb : ∀ i ≤ J, 1 ≤ b i := fun i hi => hHpos.trans (hscale.2.2.2.2.1 i hi).1
  have hreadP : ∀ i ≤ J, G i*p i = P i := by
    intro i hi
    dsimp [p]
    field_simp [(hG i hi).ne']
  have hreadQ : ∀ i ≤ J, G i*Real.exp (3*η*b i)*q i = Q i := by
    intro i hi
    dsimp [q]
    rw [show -3*η*b i = -(3*η*b i) by ring, Real.exp_neg]
    field_simp [(hG i hi).ne', (Real.exp_pos (3*η*b i)).ne']
  have hl' : ∀ i < J, loss i ≤ Bv*G i*(p i/b i+Real.exp (3*η*b i)*q i) := by
    intro i hi
    have hp_non : 0 ≤ P i/b i := div_nonneg (hnon i hi.le).1
      (le_trans (by norm_num) (hb i hi.le))
    have hq_non := (hnon i hi.le).2.1
    calc
      loss i ≤ B*(P i/b i+R i) := hl i hi
      _ ≤ B*(P i/b i+B*Q i) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hr i hi)) (by linarith)
      _ = B*(P i/b i)+B*B*Q i := by ring
      _ ≤ Bv*(P i/b i)+Bv*Q i := add_le_add
        (mul_le_mul_of_nonneg_right hBv hp_non) (mul_le_mul_of_nonneg_right hBv₂ hq_non)
      _ = _ := by rw [← hreadP i hi.le, ← hreadQ i hi.le]; ring
  have hb₀ : b 0 = β := hscale.2.1
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) (hHpos.trans hβ)
  have hV' : V ≤ Bv*E/b 0+(∑ i ∈ Finset.range J, loss i)+
      K*G J*Real.exp (3*η*b J)*q J := by
    have hQJ : K*G J*Real.exp (3*η*b J)*q J = K*Q J := by
      calc
        _ = K*(G J*Real.exp (3*η*b J)*q J) := by ring
        _ = _ := by rw [hreadQ J le_rfl]
    rw [hb₀,hQJ]
    exact hV.trans (add_le_add (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBv hE) hβpos.le) le_rfl) le_rfl)
  have hf := gapThreeSumFinish J E Cabs Bv K η V b G p q loss
    hE hCabs.le hBvp hK.le hη.le hb (fun i hi => (hG i hi).le)
    (fun i hi => (hbound i hi).1) (fun i hi => (hbound i hi).2.2) hl' hV'
  rw [hb₀] at hf
  obtain ⟨hGJ,_,hβscale⟩ := hts β hβ J b G hscale
  have hβi : β⁻¹ ≤ Ct*tBeta 3 β :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (L:ℝ)^(2*J)/β)).trans hβscale
  have hws' := (hws β hβ J b G hscale).trans (mul_le_mul_of_nonneg_left hGJ hCw.le)
  calc
    V ≤ E*(Bv/β+(2*Bv+K)*Cabs*
      (∑ i ∈ Finset.range (J+1), G i*Real.exp (3*η*b i))) := hf
    _ ≤ E*(Bv*(Ct*tBeta 3 β)+(2*Bv+K)*Cabs*(Cw*(Ct*tBeta 3 β))) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hβi hBvp)
        (mul_le_mul_of_nonneg_left hws' (by positivity))) hE
    _ = _ := by ring

end SigmaModel
