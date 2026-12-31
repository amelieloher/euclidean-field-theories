module

public import YMFlow.M3.Proofs.Compare.Der
public import Mathlib.Tactic.Module

/-!
# l.compare: the derivative of (e.functional) along a straight line of pairs

Along `G + hD`, `N + hE` every graph of (e.functional) is a polynomial of degree at most three in `h` with
coefficients in the power series (`PF`); the derivative at `h = 0` is the linear coefficient (`fun_deriv`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- A polynomial of degree at most three in `h` with the linear coefficient `B`. -/
@[expose] def PF (f : ℝ → T3) (B : T3) : Prop := ∃ A C D : T3, ∀ h : ℝ, f h = A + h • B + h ^ 2 • C + h ^ 3 • D

theorem PF.add {f g : ℝ → T3} {B B' : T3} (hf : PF f B) (hg : PF g B') : PF (fun h => f h + g h) (B + B') := by
  obtain ⟨A, C, D, e⟩ := hf
  obtain ⟨A', C', D', e'⟩ := hg
  exact ⟨A + A', C + C', D + D', fun h => by simp only [e, e']; module⟩

theorem PF.sub {f g : ℝ → T3} {B B' : T3} (hf : PF f B) (hg : PF g B') : PF (fun h => f h - g h) (B - B') := by
  obtain ⟨A, C, D, e⟩ := hf
  obtain ⟨A', C', D', e'⟩ := hg
  exact ⟨A - A', C - C', D - D', fun h => by simp only [e, e']; module⟩

theorem PF.smul {f : ℝ → T3} {B : T3} (hf : PF f B) (c : ℝ) : PF (fun h => c • f h) (c • B) := by
  obtain ⟨A, C, D, e⟩ := hf
  exact ⟨c • A, c • C, c • D, fun h => by simp only [e]; module⟩

theorem PF.deriv {f : ℝ → T3} {B : T3} (hf : PF f B) (θ : ℝ) (n : Fin 3) : HasDerivAt (fun ϑ => f (ϑ - θ) n) (B n) θ := by
  obtain ⟨A, C, D, e⟩ := hf
  exact hasDerivAt_T3 (f := fun ϑ => f (ϑ - θ)) (fun ϑ => e (ϑ - θ)) n

theorem PF.congr {f g : ℝ → T3} {B : T3} (hf : PF f B) (e : ∀ h, g h = f h) : PF g B := by
  obtain ⟨A, C, D, e'⟩ := hf
  exact ⟨A, C, D, fun h => (e h).trans (e' h)⟩

/-- A sum with one vertex of a quadratic polynomial in `h`. -/
theorem CG_quad {ι : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P₀ P₁ P₂ : (ι → JSlot N) → T3}
    (h₀ : SmC b a w P₀) (h₁ : SmC b a w P₁) (h₂ : SmC b a w P₂) :
    PF (fun h => CG b a w fun s => P₀ s + h • P₁ s + h ^ 2 • P₂ s) (CG b a w P₁) := by
  refine ⟨CG b a w P₀, CG b a w P₂, 0, fun h => ?_⟩
  unfold CG
  rw [smul_zero, add_zero, ← h₁.summable.tsum_const_smul h, ← h₂.summable.tsum_const_smul (h ^ 2),
    ← h₀.summable.tsum_add (h₁.summable.const_smul h), ← (h₀.summable.add (h₁.summable.const_smul h)).tsum_add
      (h₂.summable.const_smul (h ^ 2))]
  refine tsum_congr fun s => ?_
  split_ifs
  · simp only [smul_add, smul_comm h, smul_comm (h ^ 2)]
  · simp

theorem smC_add {ι : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P Q : (ι → JSlot N) → T3} (h : SmC b a w P)
    (h' : SmC b a w Q) : SmC b a w fun s => P s + Q s := by
  have := Sm.add h h'
  unfold SmC
  unfold Sm at this ⊢
  refine this.congr fun s => congrArg n3 ?_
  dsimp only
  split_ifs
  · exact (smul_add _ _ _).symm
  · exact add_zero 0

theorem smC_zero {ι : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} : SmC (N := N) b a w fun _ => (0 : T3) := by
  unfold SmC Sm
  exact summable_zero.congr fun s => by dsimp only; split_ifs <;> simp [n3_zero]

/-! ## The graphs of (e.functional) along the line -/

section Pieces

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {G D : TKer N JLink JLink} {Nk E : TKer N (Pt ℤ) JLink}
  (hG : KJ K.b (fun _ : Unit => 1) fun _ => G) (hD : KJ K.b (fun _ : Unit => 1) fun _ => D)
  (hN : KP K.b (fun _ : Unit => 1) fun _ => Nk) (hE : KP K.b (fun _ : Unit => 1) fun _ => E)

theorem pf_QW (hG : KJ K.b (fun _ : Unit => 1) fun _ => G) (hD : KJ K.b (fun _ : Unit => 1) fun _ => D) :
    PF (fun h => CG K.b 0 w1 (QW K X W1 H (G + h • D))) (CG K.b 0 w1 (QW K X W1 H D)) := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a⟩ := qw_bd K X W1 H hG h0
  obtain ⟨_, _, a'⟩ := qw_bd K X W1 H hD h0
  refine (CG_quad (a ()).1 (a' ()).1 smC_zero).congr fun h => congrArg (CG K.b 0 w1) (funext fun s => ?_)
  simp only [QW, sG_lin, lin_add, lin_smul, smul_zero, add_zero, mul_add, mul_smul_comm]

include hG hD in
theorem pf_Q4 : PF (fun h => CG K.b 0 w1 (Q4 K X W0 (G + h • D) (G + h • D)))
    (CG K.b 0 w1 (Q4 K X W0 D G) + CG K.b 0 w1 (Q4 K X W0 G D)) := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := q4_bd K X W0 hG h0 hG h0 0
  obtain ⟨_, _, a2⟩ := q4_bd K X W0 hD h0 hG h0 0
  obtain ⟨_, _, a3⟩ := q4_bd K X W0 hG h0 hD h0 0
  obtain ⟨_, _, a4⟩ := q4_bd K X W0 hD h0 hD h0 0
  rw [← CG_add (a2 ()).1 (a3 ()).1]
  refine (CG_quad (a1 ()).1 (smC_add (a2 ()).1 (a3 ()).1) (a4 ()).1).congr fun h =>
    congrArg (CG K.b 0 w1) (funext fun s => ?_)
  simp only [Q4, sG_lin, lin_add, lin_smul, smul_T3, hT_pow]
  ring

include hG hD hN hE in
theorem pf_QD : PF (fun h => CG K.b 2 w1 (QD K X (Nk + h • E) (G + h • D)))
    (CG K.b 2 w1 (QD K X E G) + CG K.b 2 w1 (QD K X Nk D)) := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨_, _, a1⟩ := qd_bd K X hN h0 hG h0 2
  obtain ⟨_, _, a2⟩ := qd_bd K X hE h0 hG h0 2
  obtain ⟨_, _, a3⟩ := qd_bd K X hN h0 hD h0 2
  obtain ⟨_, _, a4⟩ := qd_bd K X hE h0 hD h0 2
  rw [← CG_add (a2 ()).1 (a3 ()).1]
  refine (CG_quad (a1 ()).1 (smC_add (a2 ()).1 (a3 ()).1) (a4 ()).1).congr fun h =>
    congrArg (CG K.b 2 w1) (funext fun s => ?_)
  simp only [QD, sG_lin, sN_lin, lin_add, lin_smul, smul_T3, hT_pow]
  ring

variable {χ : ℝ → ℝ} {R : ℝ}

include hG hD in
theorem pf_cub (hχ : IsCutoff χ) (hR : 2 ≤ R) :
    PF (fun h => Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG (G + h • D)) (sG (G + h • D))
      (sG (G + h • D)))
      (Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG D) (sG G) (sG G) +
        Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG D) (sG G) +
        Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG G) (sG D)) := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hv := du_joint K X (vok_vP K X W0 2)
  have kG := kg_sG K hG h0
  have kD := kg_sG K hD h0
  obtain ⟨Q₂, Q₃, e⟩ := two_var (YMFlow.Lib.Misc.K_b_pos K) hv hv kG kG kG kD kD kD (wC_ok (N := N) hχ hR).1 0 (wC_ok (N := N) hχ hR).2 (.inl 0)
  exact ⟨_, Q₂, Q₃, fun h => by simp only [sG_lin]; exact e h⟩

include hG hD hN hE in
theorem pf_gh (hχ : IsCutoff χ) (hR : 2 ≤ R) :
    PF (fun h => Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG (G + h • D)) (sN (Nk + h • E)).adj
      (sN (Nk + h • E)))
      (Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG D) (sN Nk).adj (sN Nk) +
        Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN E).adj (sN Nk) +
        Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN Nk).adj (sN E)) := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  obtain ⟨Q₂, Q₃, e⟩ := two_var (YMFlow.Lib.Misc.K_b_pos K) (du_joint K X (vok_gV1 K X)) (du_joint K X (vok_gV2 K X))
    (kg_sG K hG h0) (kg_sN K hN h0).adj (kg_sN K hN h0) (kg_sG K hD h0) (kg_sN K hE h0).adj (kg_sN K hE h0)
    (wL_ok (N := N) hχ hR).1 0 (wL_ok (N := N) hχ hR).2 (.inl 0)
  exact ⟨_, Q₂, Q₃, fun h => by simp only [sG_lin, sN_lin, adj_lin]; exact e h⟩

/-- The derivative of (e.functional) along `G + hD`, `N + hE`. -/
@[expose] def dF (G D : TKer N JLink JLink) (Nk E : TKer N (Pt ℤ) JLink) (ψ : (Dir → ℝ) → ℝ) : T3 :=
  (1 / 2 : ℝ) • CG K.b 0 w1 (QW K X W1 H D) + (1 / 8 : ℝ) • (CG K.b 0 w1 (Q4 K X W0 D G) + CG K.b 0 w1 (Q4 K X W0 G D)) -
    (1 / 2 : ℝ) • (CG K.b 2 w1 (QD K X E G) + CG K.b 2 w1 (QD K X Nk D)) +
    (-(1 / 12 : ℝ) • (Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b ψ) (sG D) (sG G) (sG G) +
        Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b ψ) (sG G) (sG D) (sG G) +
        Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b ψ) (sG G) (sG G) (sG D)) +
      (1 / 2 : ℝ) • (Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b ψ) (sG D) (sN Nk).adj (sN Nk) +
        Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b ψ) (sG G) (sN E).adj (sN Nk) +
        Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b ψ) (sG G) (sN Nk).adj (sN E)))

include hG hD hN hE in
/-- **The derivative of (e.functional)** along a straight line of pairs. -/
theorem fun_deriv (hχ : IsCutoff χ) (hR : 2 ≤ R) (θ : ℝ) (n : Fin 3) :
    HasDerivAt (fun ϑ => (jointSpace K W0 X W1 H).functional (G + (ϑ - θ) • D).lab (Nk + (ϑ - θ) • E).lab (chiR χ R) n)
      (dF K X W0 W1 H G D Nk E (chiR χ R) n) θ := by
  have h0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have pf := ((((pf_QW K X W1 H hG hD).smul (1 / 2)).add ((pf_Q4 K X W0 hG hD).smul (1 / 8))).sub
    ((pf_QD K X hG hD hN hE).smul (1 / 2))).add (((pf_cub K X W0 hG hD hχ hR).smul (-(1 / 12))).add
    ((pf_gh K X hG hD hN hE hχ hR).smul (1 / 2)))
  refine (pf.deriv θ n).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ϑ => ?_)
  have kG : KJ K.b (fun _ : Unit => 1) fun _ => G + (ϑ - θ) • D := hG.add (hD.smul (ϑ - θ)) h0
  have kN : KP K.b (fun _ : Unit => 1) fun _ => Nk + (ϑ - θ) • E := hN.add (hE.smul (ϑ - θ)) h0
  have hv := du_joint K X (vok_vP K X W0 2)
  exact fun_conv K X W0 W1 H kG kN
    (sm_two_w hb hv hv (kg_sG K kG h0) (kg_sG K kG h0) (kg_sG K kG h0) (wC_ok (N := N) hχ hR).1 0 (wC_ok hχ hR).2 (.inl 0))
    (sm_two_w hb (du_joint K X (vok_gV1 K X)) (du_joint K X (vok_gV2 K X)) (kg_sG K kG h0) (kg_sN K kN h0).adj
      (kg_sN K kN h0) (wL_ok (N := N) hχ hR).1 0 (wL_ok hχ hR).2 (.inl 0)) n

end Pieces

end YMFlow.M3.Proofs.Compare
