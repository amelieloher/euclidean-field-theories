module

public import YMFlow.M3.Proofs.Compare.Loc2

/-!
# l.compare: the local terms

The terms of one vertex of the derivative and of the variation (e.var) differ by graphs with one far line
(`ℳ - χ_Rℳ`), at most `A R⁻¹` (`loc_W`, `loc_4`, `loc_D`); the graph of `Φ⁗` is symmetric in its two lines (`q4_symm`)
and the graph of `𝒟_{ij}` may be summed with its cell at the slot `1` or `2` (`qd_move`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

section Gen

variable {S S' : Type} {dS : SiteData S} {dS' : SiteData S'}

theorem kg_of_kr {F : ℝ → TKer N S S'} (h : KR dS dS' F) : ∃ k : ℝ, KG dS dS' (fun R : RI => R.1 ^ k) fun R => F R.1 := by
  obtain ⟨C, k, hC, K, h⟩ := h
  exact ⟨k, C, hC, K, fun R n s s' α β => h R.1 R.2 n s s' α β⟩

theorem KR.congr {F G : ℝ → TKer N S S'} (h : KR dS dS' F) (e : ∀ R, 2 ≤ R → G R = F R) : KR dS dS' G := by
  obtain ⟨C, k, hC, K, h⟩ := h
  exact ⟨C, k, hC, K, fun R hR n s s' α β => by rw [e R hR]; exact h R hR n s s' α β⟩

theorem kg_at {F : ℝ → TKer N S S'} (h : KR dS dS' F) {R : ℝ} (hR : 2 ≤ R) : KG dS dS' (fun _ : Unit => 1) fun _ => F R := by
  obtain ⟨C, k, hC, K, h⟩ := h
  exact ⟨C * R ^ k, mul_nonneg hC (Real.rpow_nonneg (by linarith) _), K, fun _ n s s' α β => by
    rw [mul_one]; exact h R hR n s s' α β⟩

end Gen

theorem q_line {b : ℕ} {m : ℕ} {L : ℝ → TKer N JSite JSite} (h : KR (jointSiteSites b) (jointSiteSites b) L) (x y : Fin m) :
    ∃ C k : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ s : Fin m → JSlot N,
      n3 (lin (L R) ![s x, s y]) ≤ C * R ^ k * (1 + wt (jointSiteSites b) s) ^ K := by
  obtain ⟨k, hk⟩ := kg_of_kr h
  obtain ⟨C, hC, K, hP⟩ := pg_line hk (fun R => Real.rpow_nonneg (by linarith [R.2]) _) x y
  exact ⟨C, k, hC, K, fun R hR s => hP ⟨R, hR⟩ s⟩

section Lin

variable {ι : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P Q : (ι → JSlot N) → T3}

theorem CG_subP (h : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • P s else 0)
    (h' : Sm fun s : ι → JSlot N => if sCellPt b (s a).1 = 0 then w (fun r => (s r).1) • Q s else 0) :
    CG b a w (fun s => P s - Q s) = CG b a w P - CG b a w Q := by
  unfold CG
  rw [← h.summable.tsum_sub h'.summable]
  refine tsum_congr fun s => ?_
  split_ifs
  · exact smul_sub _ _ _
  · exact (sub_zero _).symm

end Lin

theorem sG_sub (A B : TKer N JLink JLink) : sG (A - B) = sG A - sG B := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  all_goals exact (sub_zero (0 : LieEnd N)).symm

theorem sN_sub (A B : TKer N (Pt ℤ) JLink) : sN (A - B) = sN A - sN B := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y
  · exact (sub_zero (0 : LieEnd N)).symm
  · exact (sub_zero (0 : LieEnd N)).symm
  · rfl
  · exact (sub_zero (0 : LieEnd N)).symm

theorem lin_sub (L L' : TKer N JSite JSite) (s : Fin 2 → JSlot N) : lin (L - L') s = lin L s - lin L' s := rfl

section Move

variable {b : ℕ} {X : Lie N}

theorem cm_sG {G : TKer N JLink JLink} (h : G.CommMagnetic X (jointLinkSites b) (jointLinkSites b)) :
    (sG G).CommMagnetic X (jointSiteSites b) (jointSiteSites b) :=
  commMagnetic_sblk h Lib.Resolvent.sz_cm_zero Lib.Resolvent.sz_cm_zero

theorem cm_sN {Nk : TKer N (Pt ℤ) JLink} (h : Nk.CommMagnetic X (finePtSites b) (jointLinkSites b)) :
    (sN Nk).CommMagnetic X (jointSiteSites b) (jointSiteSites b) :=
  commMagnetic_sblk Lib.Resolvent.sz_cm_zero Lib.Resolvent.sz_cm_zero h

/-- Two lines on the slots `(0, 1)` and `(2, 3)` are covariant. -/
theorem cv_ll {L L' : TKer N JSite JSite} (h : Cv X (jointSiteSites b) (lin L))
    (h' : Cv X (jointSiteSites b) (lin L')) :
    Cv X (jointSiteSites b) fun s : Fin 4 → JSlot N => lin L ![s 0, s 1] * lin L' ![s 2, s 3] := by
  have e : (fun s : Fin 4 → JSlot N => lin L ![s 0, s 1] * lin L' ![s 2, s 3]) = fun s =>
      lin L (fun r => s ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inl r))) *
        lin L' fun r => s ((finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) (.inr r)) := by
    funext s
    congr 2 <;> funext r <;> fin_cases r <;> rfl
  rw [e]
  exact Cv.prod h h' _

/-- Two lines on the slots `(1, 0)` and `(2, 3)` are covariant. -/
theorem cv_ll' {L L' : TKer N JSite JSite} (h : Cv X (jointSiteSites b) (lin L))
    (h' : Cv X (jointSiteSites b) (lin L')) :
    Cv X (jointSiteSites b) fun s : Fin 4 → JSlot N => lin L ![s 1, s 0] * lin L' ![s 2, s 3] := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv.trans (Equiv.swap 0 1)
  have e1 : (fun s : Fin 4 → JSlot N => lin L ![s 1, s 0] * lin L' ![s 2, s 3]) = fun s =>
      lin L (fun r => s (e (.inl r))) * lin L' fun r => s (e (.inr r)) := by
    funext s
    congr 2 <;> funext r <;> fin_cases r <;> rfl
  rw [e1]
  exact Cv.prod h h' e

end Move

section Joint

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

theorem varG_adj (M : TKer N (Pt ℤ) JLink) : (varG K X M).adj = varG K X M := by
  rw [varG_eq, YMFlow.Lib.SUChart.adj_sub, YMFlow.Lib.SUChart.adj_adj_Compositions]
  have e : ∀ F : TKer N JLink JLink, (-F).adj = -F.adj := fun F => by funext n s s'; exact Matrix.transpose_neg _
  rw [e]
  abel

theorem kr_varG {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) :
    KR (jointLinkSites K.b) (jointLinkSites K.b) fun R => varG K X (M R) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h := kr_mul (sok_finePts hb) (finCell_finePt hb) (sbnd_of_bnd (bnd_Dj K X)) hM
  exact (h.neg.sub h.adj).congr fun R _ => varG_eq K X (M R)

theorem kr_varN {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) :
    KR (finePtSites K.b) (jointLinkSites K.b) fun R => varN K W0 X (M R) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h := kr_mul (sok_jointLink hb) (finCell_jointLink hb) (sbnd_of_bnd (bnd_Kj K W0 X)).adj hM.adj
  refine h.adj.congr fun R _ => ?_
  rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions,
    YMFlow.Lib.SUChart.adj_adj_Compositions]
  rfl

theorem kr_cutM {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N (Pt ℤ) JLink}
    (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) :
    KR (finePtSites K.b) (jointLinkSites K.b) fun R => cutM K χ R (M R) :=
  hM.cutoff (fun R => chiR χ R) fun R y => YMFlow.Lib.Misc.chiR_abs hχ R y

theorem n3_one_T3 : n3 (1 : T3) = 1 := by
  simp [n3]

section Sym

variable {G D : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink} (hG : KJ K.b (fun _ : Unit => 1) fun _ => G)
  (cG : Cv X (jointSiteSites K.b) (lin (sG G)))

include hG cG

/-- **The graph of `Φ⁗` is symmetric in its two lines.** -/
theorem q4_symm (hD : KJ K.b (fun _ : Unit => 1) fun _ => D) (cD : Cv X (jointSiteSites K.b) (lin (sG D))) :
    CG K.b 0 w1 (Q4 K X W0 G D) = CG K.b 0 w1 (Q4 K X W0 D G) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  let σ : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  have h1 : CG K.b (σ 2) w1 (Q4 K X W0 G D) = _ := CG_relabel (N := N) σ 2 w1 (Q4 K X W0 G D)
  have e1 : (fun s : Fin 4 → JSlot N => Q4 K X W0 G D fun r => s (σ.symm r)) = Q4 K X W0 D G := by
    funext s
    simp only [Q4]
    rw [vP_perm K X W0 3 σ.symm s, mul_comm (lin (sG G) _)]
    rfl
  have hm := cell_move hb (cv_of_vok (vok_vP K X W0 3) ()) (cv_ll cD cG) (w := w1) (fun _ _ => rfl) 2 0
    (fun c => by obtain ⟨_, _, a⟩ := q4_bd K X W0 hD h0 hG h0 c; exact (a ()).1)
  exact h1.trans ((congrArg (CG K.b 2 w1) e1).trans hm)

/-- **The graph of `𝒟` may be summed with its cell at the slot `1` or `2`.** -/
theorem qd_move (hN : KP K.b (fun _ : Unit => 1) fun _ => Nk) (cN : Cv X (jointSiteSites K.b) (lin (sN Nk))) :
    CG K.b 1 w1 (QD K X Nk G) = CG K.b 2 w1 (QD K X Nk G) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  exact cell_move hb (cv_of_vok (vok_vD K X 2) ()) (cv_ll' cN cG) (w := w1) (fun _ _ => rfl) 1 2
    (fun c => by obtain ⟨_, _, a⟩ := qd_bd K X hN h0 hG h0 c; exact (a ()).1)

end Sym

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M)

include hχ hM

/-- **The graphs of `𝒲''`.** -/
theorem loc_W : ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → n3 (CG K.b 0 w1 (QW K X W1 H (varG K X (M R))) -
    CG K.b 0 w1 (QW K X W1 H (varG K X (cutM K χ R (M R))))) ≤ A * R⁻¹ := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨A, hA⟩ := far_cg hb (vok_vW K X W1 H 1) (far_sG (far_varG K X hχ hM)) (Q := fun _ _ => (1 : T3))
    ⟨1, 0, zero_le_one, 0, fun R _ s => by rw [n3_one_T3, Real.rpow_zero, pow_zero, mul_one, mul_one]⟩ 1 0 0
  refine ⟨A, fun R hR => ?_⟩
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qw_bd K X W1 H (kg_at (kr_varG K X hM) hR) h0
  obtain ⟨_, _, a2⟩ := qw_bd K X W1 H (kg_at (kr_varG K X (kr_cutM K hχ hM)) hR) h0
  rw [← CG_subP (a1 ()).1 (a2 ()).1]
  refine le_of_eq_of_le ?_ (hA R hR).2
  refine congrArg n3 (congrArg (CG K.b 0 w1) (funext fun s => ?_))
  simp only [QW, sG_sub, lin_sub, mul_sub, mul_one]

/-- **The graphs of `Φ⁗`.** -/
theorem loc_4 {G : ℝ → TKer N JLink JLink} (hG : KR (jointLinkSites K.b) (jointLinkSites K.b) G) :
    ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → n3 (CG K.b 0 w1 (Q4 K X W0 (varG K X (M R)) (G R)) -
      CG K.b 0 w1 (Q4 K X W0 (varG K X (cutM K χ R (M R))) (G R))) ≤ A * R⁻¹ := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨A, hA⟩ := far_cg hb (vok_vP K X W0 3) (far_sG (far_varG K X hχ hM))
    (Q := fun R s => lin (sG (G R)) ![s 2, s 3]) (q_line (kr_sG hG) 2 3) 0 1 0
  refine ⟨A, fun R hR => ?_⟩
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := q4_bd K X W0 (kg_at (kr_varG K X hM) hR) h0 (kg_at hG hR) h0 0
  obtain ⟨_, _, a2⟩ := q4_bd K X W0 (kg_at (kr_varG K X (kr_cutM K hχ hM)) hR) h0 (kg_at hG hR) h0 0
  rw [← CG_subP (a1 ()).1 (a2 ()).1]
  refine le_of_eq_of_le ?_ (hA R hR).2
  refine congrArg n3 (congrArg (CG K.b 0 w1) (funext fun s => ?_))
  simp only [Q4, sG_sub, lin_sub]
  ring

/-- **The graphs of `𝒟` with the line `varG`.** -/
theorem loc_D {Nk : ℝ → TKer N (Pt ℤ) JLink} (hN : KR (finePtSites K.b) (jointLinkSites K.b) Nk) :
    ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → n3 (CG K.b 2 w1 (QD K X (Nk R) (varG K X (M R))) -
      CG K.b 2 w1 (QD K X (Nk R) (varG K X (cutM K χ R (M R))))) ≤ A * R⁻¹ := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨A, hA⟩ := far_cg hb (vok_vD K X 2) (far_sG (far_varG K X hχ hM))
    (Q := fun R s => lin (sN (Nk R)) ![s 1, s 0]) (q_line (kr_sN hN) 1 0) 2 3 2
  refine ⟨A, fun R hR => ?_⟩
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qd_bd K X (kg_at hN hR) h0 (kg_at (kr_varG K X hM) hR) h0 2
  obtain ⟨_, _, a2⟩ := qd_bd K X (kg_at hN hR) h0 (kg_at (kr_varG K X (kr_cutM K hχ hM)) hR) h0 2
  rw [← CG_subP (a1 ()).1 (a2 ()).1]
  refine le_of_eq_of_le ?_ (hA R hR).2
  refine congrArg n3 (congrArg (CG K.b 2 w1) (funext fun s => ?_))
  simp only [QD, sG_sub, lin_sub]
  ring

/-- **The graphs of `𝒟` with the line `varN`.** -/
theorem loc_E {G : ℝ → TKer N JLink JLink} (hG : KR (jointLinkSites K.b) (jointLinkSites K.b) G) :
    ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → n3 (CG K.b 2 w1 (QD K X (varN K W0 X (M R)) (G R)) -
      CG K.b 2 w1 (QD K X (varN K W0 X (cutM K χ R (M R))) (G R))) ≤ A * R⁻¹ := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨A, hA⟩ := far_cg hb (vok_vD K X 2) (far_sN (far_varN K X hχ hM W0))
    (Q := fun R s => lin (sG (G R)) ![s 2, s 3]) (q_line (kr_sG hG) 2 3) 1 0 2
  refine ⟨A, fun R hR => ?_⟩
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qd_bd K X (kg_at (kr_varN K X W0 hM) hR) h0 (kg_at hG hR) h0 2
  obtain ⟨_, _, a2⟩ := qd_bd K X (kg_at (kr_varN K X W0 (kr_cutM K hχ hM)) hR) h0 (kg_at hG hR) h0 2
  rw [← CG_subP (a1 ()).1 (a2 ()).1]
  refine le_of_eq_of_le ?_ (hA R hR).2
  refine congrArg n3 (congrArg (CG K.b 2 w1) (funext fun s => ?_))
  simp only [QD, sN_sub, lin_sub]
  ring

end Joint

end YMFlow.M3.Proofs.Compare
