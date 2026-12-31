module

public import YMFlow.M3.Proofs.Compare.Conv2

/-!
# l.compare: the functional and its variation as graphs

(e.functional) and (e.var) on the joint space as linear combinations of the sums `CG` and `Two`; the sums with one vertex
converge absolutely and are bounded by the growth of the lines.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-! ## The bounds with one vertex -/

theorem du_joint {m : ℕ} {V : (Fin (m + 1) → JSlot N) → T3} (h : VOk X (jointSiteSites K.b) fun _ : Unit => V) :
    DU (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => V :=
  du_of_vok h (sok_jointSite (YMFlow.Lib.Misc.K_b_pos K)) (finCell_jointSite (YMFlow.Lib.Misc.K_b_pos K))

/-- A vertex and lines of polynomial growth. -/
theorem one_bd {m : ℕ} {V : (Fin (m + 1) → JSlot N) → T3} (hV : VOk X (jointSiteSites K.b) fun _ : Unit => V) {κ : Type} {Λ : κ → ℝ}
    {P : κ → (Fin (m + 1) → JSlot N) → T3} (hP : PG (jointSiteSites K.b) Λ P) (hΛ : ∀ i, 0 ≤ Λ i) (a : Fin (m + 1)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, SmC K.b a w1 (fun s => V s * P i s) ∧ n3 (CG K.b a w1 fun s => V s * P i s) ≤ A * Λ i := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨B, hB⟩ := cell_bdd hb
  obtain ⟨c, hc, C, hC, k, h⟩ := du_joint K X hV
  have h1 : DU (jointSiteSites K.b) (fun _ : κ => 1) fun _ => V := ⟨c, hc, C, hC, k, fun _ s => h () s⟩
  obtain ⟨A, hA, h2⟩ := ((h1.mul hP fun _ => zero_le_one).sm (sok_jointSite hb) (finCell_jointSite hb) (fun i => by
    rw [one_mul]; exact hΛ i) a hB)
  refine ⟨A, hA, fun i => ?_⟩
  have e : (fun s : Fin (m + 1) → JSlot N => if sCellPt K.b (s a).1 = 0 then w1 (fun r => (s r).1) • (V s * P i s) else 0) =
      fun s => if sCellPt K.b (s a).1 = 0 then V s * P i s else 0 := funext fun s => by
    split_ifs
    · exact one_smul ℝ _
    · rfl
  have h3 := h2 i
  rw [one_mul] at h3
  have h4 : SmC K.b a w1 fun s => V s * P i s := by
    unfold SmC
    rw [e]
    exact h3.1
  refine ⟨h4, (YMFlow.Lib.Ward.n3_tsum_le h4).trans ?_⟩
  rw [show (fun s : Fin (m + 1) → JSlot N => n3 (if sCellPt K.b (s a).1 = 0 then w1 (fun r => (s r).1) • (V s * P i s) else 0)) =
    fun s => n3 (if sCellPt K.b (s a).1 = 0 then V s * P i s else 0) from funext fun s => congrArg n3 (congrFun e s)]
  exact h3.2

/-- Polynomial growth of the kernels on the joint links. -/
abbrev KJ {κ : Type} (b : ℕ) (Λ : κ → ℝ) (G : κ → TKer N JLink JLink) : Prop := KG (jointLinkSites b) (jointLinkSites b) Λ G
/-- Polynomial growth of the kernels from the fields to the gauge parameters. -/
abbrev KP {κ : Type} (b : ℕ) (Λ : κ → ℝ) (G : κ → TKer N (Pt ℤ) JLink) : Prop := KG (finePtSites b) (jointLinkSites b) Λ G

section Lines

variable {κ : Type} {Λ Λ' : κ → ℝ} {G G' : κ → TKer N JLink JLink} {Nk : κ → TKer N (Pt ℤ) JLink}

theorem kg_sG (h : KJ K.b Λ G) (hΛ : ∀ i, 0 ≤ Λ i) : KG (jointSiteSites K.b) (jointSiteSites K.b) Λ fun i => sG (G i) :=
  kg_sblk h KG.zero KG.zero hΛ

theorem kg_sN (h : KP K.b Λ Nk) (hΛ : ∀ i, 0 ≤ Λ i) : KG (jointSiteSites K.b) (jointSiteSites K.b) Λ fun i => sN (Nk i) :=
  kg_sblk KG.zero KG.zero h hΛ

theorem qw_bd (h : KJ K.b Λ G) (hΛ : ∀ i, 0 ≤ Λ i) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    SmC K.b 0 w1 (QW K X W1 H (G i)) ∧ n3 (CG K.b 0 w1 (QW K X W1 H (G i))) ≤ A * Λ i :=
  one_bd K X (vok_vW K X W1 H 1) (pg_line (kg_sG K h hΛ) hΛ 1 0) hΛ 0

theorem q4_bd (h : KJ K.b Λ G) (hΛ : ∀ i, 0 ≤ Λ i) (h' : KJ K.b Λ' G') (hΛ' : ∀ i, 0 ≤ Λ' i) (a : Fin 4) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    SmC K.b a w1 (Q4 K X W0 (G i) (G' i)) ∧ n3 (CG K.b a w1 (Q4 K X W0 (G i) (G' i))) ≤ A * (Λ i * Λ' i) :=
  one_bd K X (vok_vP K X W0 3) ((pg_line (kg_sG K h hΛ) hΛ 0 1).mul (pg_line (kg_sG K h' hΛ') hΛ' 2 3) hΛ)
    (fun i => mul_nonneg (hΛ i) (hΛ' i)) a

theorem qd_bd (h : KP K.b Λ Nk) (hΛ : ∀ i, 0 ≤ Λ i) (h' : KJ K.b Λ' G) (hΛ' : ∀ i, 0 ≤ Λ' i) (a : Fin 4) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i,
    SmC K.b a w1 (QD K X (Nk i) (G i)) ∧ n3 (CG K.b a w1 (QD K X (Nk i) (G i))) ≤ A * (Λ i * Λ' i) :=
  one_bd K X (vok_vD K X 2) ((pg_line (kg_sN K h hΛ) hΛ 1 0).mul (pg_line (kg_sG K h' hΛ') hΛ' 2 3) hΛ)
    (fun i => mul_nonneg (hΛ i) (hΛ' i)) a

end Lines

/-! ## The functional and the variation -/

section Formulas

variable {G dG : TKer N JLink JLink} {Nk dN : TKer N (Pt ℤ) JLink} (hG : KJ K.b (fun _ : Unit => 1) fun _ => G)
  (hN : KP K.b (fun _ : Unit => 1) fun _ => Nk)

include hG hN

/-- **(e.functional) as graphs.** -/
theorem fun_conv {ψ : (Dir → ℝ) → ℝ}
    (h₁ : SmC K.b (.inl 0) (wC K.b ψ) fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG G) (sG G) (sG G) s)
    (h₂ : SmC K.b (.inl 0) (wL K.b ψ) fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN Nk).adj (sN Nk) s) (n : Fin 3) :
    (jointSpace K W0 X W1 H).functional G.lab Nk.lab ψ n =
      ((1 / 2 : ℝ) • CG K.b 0 w1 (QW K X W1 H G) + (1 / 8 : ℝ) • CG K.b 0 w1 (Q4 K X W0 G G) -
        (1 / 2 : ℝ) • CG K.b 2 w1 (QD K X Nk G) +
        (-(1 / 12 : ℝ) • Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b ψ) (sG G) (sG G) (sG G) +
          (1 / 2 : ℝ) • Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b ψ) (sG G) (sN Nk).adj (sN Nk))) n := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qw_bd K X W1 H hG h0
  obtain ⟨_, _, a2⟩ := q4_bd K X W0 hG h0 hG h0 0
  obtain ⟨_, _, a3⟩ := qd_bd K X hN h0 hG h0 2
  obtain ⟨s1, e1⟩ := w_conv K X W1 H (a1 ()).1
  obtain ⟨s2, e2⟩ := q4_conv K X W0 (a2 ()).1
  obtain ⟨s3, e3⟩ := d2_conv K X (a3 ()).1
  unfold LoopSpace.functional LoopSpace.functionalLocal LoopPhi.functionalPsi
  rw [cub_conv K X W0 W1 H h₁ n, gh_conv K X W0 W1 H h₂ n]
  simp only [T3.add_ap, T3.sub_ap, T3.smul_ap, ← e1, ← e2, ← e3]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_)) rfl
  · exact tsum_of_sm s1 fun _ => T3.coefProd_two _ _ _
  · exact tsum_of_sm s2 fun _ => T3.coefProd_three _ _ _ _
  · exact tsum_of_sm s3 fun _ => T3.coefProd_three _ _ _ _

/-- **(e.var) as graphs.** -/
theorem fvar_conv (hw : WardAbsConv (jointSpace K W0 X W1 H) G.lab Nk.lab) (hdG : KJ K.b (fun _ : Unit => 1) fun _ => dG)
    (hdN : KP K.b (fun _ : Unit => 1) fun _ => dN)
    (h₁ : SmC K.b (.inl 0) w1 fun s => V22 (vP K X W0 2) (vP K X W0 2) s * L3 (sG dG.adj) (sG G.adj) (sG G) s)
    (h₂ : SmC K.b (.inl 0) w1 fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG dG.adj) (sN Nk).adj (sN Nk) s)
    (h₃ : SmC K.b (.inr 1) w1 fun s => V22 (gV1 K.b X) (gV2 K.b X) s * L3 (sG G) (sN dN).adj (sN Nk) s) (n : Fin 3) :
    (jointSpace K W0 X W1 H).functionalVar G.lab Nk.lab dG.lab dN.lab n =
      ((1 / 2 : ℝ) • CG K.b 0 w1 (QW K X W1 H dG) + (1 / 4 : ℝ) • CG K.b 0 w1 (Q4 K X W0 dG.adj G) -
        (1 / 4 : ℝ) • Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) w1 (sG dG.adj) (sG G.adj) (sG G) -
        (1 / 2 : ℝ) • CG K.b 2 w1 (QD K X Nk dG.adj) +
        (1 / 2 : ℝ) • Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) w1 (sG dG.adj) (sN Nk).adj (sN Nk) +
        Two K.b (gV1 K.b X) (gV2 K.b X) (.inr 1) w1 (sG G) (sN dN).adj (sN Nk) -
        (1 / 2 : ℝ) • CG K.b 1 w1 (QD K X dN G)) n := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qw_bd K X W1 H hdG h0
  obtain ⟨_, _, a2⟩ := q4_bd K X W0 hdG.adj h0 hG h0 0
  obtain ⟨_, _, a3⟩ := qd_bd K X hN h0 hdG.adj h0 2
  obtain ⟨_, _, a4⟩ := qd_bd K X hdN h0 hG h0 1
  obtain ⟨s1, e1⟩ := w_conv K X W1 H (a1 ()).1
  obtain ⟨s2, e2⟩ := var2_conv K X W0 (a2 ()).1
  obtain ⟨s3, e3⟩ := var3_conv K X W0 h₁
  obtain ⟨s4, e4⟩ := var4_conv K X (a3 ()).1
  obtain ⟨s5, e5⟩ := var5_conv K X h₂
  obtain ⟨s6, e6⟩ := var6_conv K X h₃
  obtain ⟨s7, e7⟩ := var7_conv K X (a4 ()).1
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  exact fv_flat hw ⟨s1, s2, s3, s4, s5, s6, s7⟩ n

end Formulas

end YMFlow.M3.Proofs.Compare
