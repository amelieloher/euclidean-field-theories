module

public import YMFlow.M3.Proofs.Compare.Moves
public import YMFlow.M3.Proofs.Compare.Cub1

/-!
# l.compare: the lines of the cut variation (Step 4, B:739-745)

The line of `-𝒟(χ_Rℳ) - (χ_Rℳ)*𝒟*` is `χ_R δ𝒢` plus the commutator and its adjoint, the line of `(χ_Rℳ)𝒦` is `χ_R δ𝒩` minus the commutator.
Accordingly the graphs of (e.var) are graphs with a weight plus graphs with a commutator line (`dline_D`, `dline_E`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The weight `ψ(m - m')` of the line `1`. -/
@[expose] def wL1 (b : ℕ) (ψ : (Dir → ℝ) → ℝ) (s : I6 → JSite) : ℝ :=
  ψ ((jointSiteSites b).pos (s (.inl 1)) - (jointSiteSites b).pos (s (.inr 1)))

theorem winv_wL1 {b : ℕ} (hb : 0 < b) (ψ : (Dir → ℝ) → ℝ) : WInv b (wL1 b ψ) := fun u s => by
  unfold wL1
  rw [(sok_jointSite hb).pos, (sok_jointSite hb).pos, add_sub_add_right_eq_sub]

theorem wL1_ok {b : ℕ} {χ : ℝ → ℝ} {R : ℝ} (hχ : IsCutoff χ) (hR : 2 ≤ R) :
    (∀ s, |wL1 b (chiR χ R) s| ≤ 1) ∧ ∀ s : I6 → JSlot N, wL1 b (chiR χ R) (fun r => (s r).1) ≠ 0 → lk b 1 s ≤ 2 * R := by
  have hc := isCut_chi hχ hR
  refine ⟨fun s => hc.le _, fun s hs => lk_le 1 s (by linarith) ?_⟩
  have h1 : enorm4 ((jointSiteSites b).pos (s (.inl 1)).1 - (jointSiteSites b).pos (s (.inr 1)).1) ≤ 2 * R :=
    not_lt.1 fun h => hs (hc.zero _ h)
  linarith [dia_nonneg (jointSiteSites b) (fun r => s (.inl r)), dia_nonneg (jointSiteSites b) fun r => s (.inr r)]

theorem smC_sub {ι : Type} {b : ℕ} {a : ι} {w : (ι → JSite) → ℝ} {P Q : (ι → JSlot N) → T3} (h : SmC b a w P) (h' : SmC b a w Q) :
    SmC b a w fun s => P s - Q s := by
  have h2 : SmC b a w fun s => (-1 : T3) * Q s := by
    refine Eq.mp (congrArg Sm (funext fun s => ?_)) (h'.mul_left (-1 : T3))
    split_ifs
    · exact mul_smul_comm _ _ _
    · exact mul_zero _
  have e : (fun s => P s - Q s) = fun s => P s + (-1 : T3) * Q s := funext fun s => by rw [neg_one_mul, sub_eq_add_neg]
  rw [e]
  exact smC_add h h2

theorem lin_sG_neg (A : TKer N JLink JLink) (x y : JSlot N) : lin (sG (-A)) ![x, y] = -lin (sG A) ![x, y] := by
  rw [lin_sG_emb, lin_sG_emb, emb_neg]

theorem lin_sG_tp (A : TKer N JLink JLink) (x y : JSlot N) : lin (sG A.adj) ![x, y] = lin (sG A) ![y, x] := by
  rw [lin_sG_emb, lin_sG_emb, ← emb_tp Sum.inl_injective Sum.inl_injective A]
  rfl

section Main

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
  {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) {R : ℝ} (hR : 2 ≤ R)

/-- The line of the cut variation of the fields. -/
theorem lin_varG_cut (M : TKer N (Pt ℤ) JLink) (x y : JSlot N) : lin (sG (varG K X (cutM K χ R M))) ![x, y] =
    chiR χ R ((jointSiteSites K.b).pos x.1 - (jointSiteSites K.b).pos y.1) • lin (sG (varG K X M)) ![x, y] +
      (lin (sG (comD K X χ R M)) ![x, y] + lin (sG (comD K X χ R M)).adj ![x, y]) := by
  have e : ∀ M : TKer N (Pt ℤ) JLink, ∀ x y : JSlot N, lin (sG (varG K X M)) ![x, y] =
      -lin (sG ((jointDker K.b X (l := 0) ![]).mul M)) ![x, y] - lin (sG ((jointDker K.b X (l := 0) ![]).mul M)) ![y, x] := fun M x y => by
    rw [varG_eq, sG_sub, lin_sub, lin_sG_neg, lin_sG_tp]
  rw [e, e, lin_adj, comD, sG_sub, lin_sub, lin_sub, lin_sG_cut, lin_sG_cut, chiR_even χ R ((jointSiteSites K.b).pos y.1)]
  module

/-- The line of the cut variation of the ghosts. -/
theorem lin_varN_cut (M : TKer N (Pt ℤ) JLink) (x y : JSlot N) : lin (sN (varN K W0 X (cutM K χ R M))).adj ![x, y] =
    chiR χ R ((jointSiteSites K.b).pos x.1 - (jointSiteSites K.b).pos y.1) • lin (sN (varN K W0 X M)).adj ![x, y] -
      lin (sN (comN K X W0 χ R M)).adj ![x, y] := by
  rw [lin_adj, lin_adj, lin_adj, comN, sN_sub, lin_sub, lin_sN_cut, chiR_even χ R ((jointSiteSites K.b).pos y.1), sub_sub_cancel]

variable {V V' : (Fin 3 → JSlot N) → T3} (hV : VOk X (jointSiteSites K.b) fun _ : Unit => V)
  (hV' : VOk X (jointSiteSites K.b) fun _ : Unit => V') {L₀ L₁ L₂ : TKer N JSite JSite}
  (h₀ : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => L₀)
  (h₁ : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => L₁)
  (h₂ : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => L₂)

include hχ hM hR in
theorem kg_comD : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => sG (comD K X χ R (M R)) :=
  kg_sG K (kg_at (kr_comD K X hχ hM) hR) fun _ => zero_le_one

include hχ hM hR in
theorem kg_comN : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => (sN (comN K X W0 χ R (M R))).adj :=
  (kg_sN1 K (kg_at (kr_comN K X W0 hχ hM) hR)).adj

include hχ hM hR in
theorem du_comD_adj : DU (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => lin (sG (comD K X χ R (M R))).adj := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h1 := ed_cut (b := K.b) hχ hR (kg_sG K (kg_at (kr_DM K X hM) hR) fun _ => zero_le_one)
  have h2 : ED K.b (emb Sum.inl Sum.inr (jointDker K.b X (l := 0) ![])) :=
    Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => dK_emb K X x y)) (ed_of_vok hb (vok_vD K X 0))
  have h3 := (emb_mul_ed hb Sum.inl_injective Sum.inr_injective Sum.inl_injective h2 (ed_cutM K hχ hM hR)).2
  refine du_of_ed (Eq.mp (congrArg (ED K.b) (funext fun x => funext fun y => ?_)) (h1.sub h3).tp)
  show _ - _ = _
  rw [lin_adj, comD, sG_sub, lin_sub, lin_sG_cut, lin_sG_emb ((jointDker K.b X (l := 0) ![]).mul (cutM K χ R (M R)))]

include hχ hM hR hV hV' h₁ h₂ in
/-- **The graphs of (e.var) with the line `δ𝒢`.** -/
theorem dline_D (a : I6) : SmC K.b a w1 (fun s => V22 V V' s * L3 (sG (varG K X (cutM K χ R (M R)))) L₁ L₂ s) ∧
    Two K.b V V' a w1 (sG (varG K X (cutM K χ R (M R)))) L₁ L₂ = Two K.b V V' a (wL K.b (chiR χ R)) (sG (varG K X (M R))) L₁ L₂ +
      (Two K.b V V' a w1 (sG (comD K X χ R (M R))) L₁ L₂ + Two K.b V V' a w1 (sG (comD K X χ R (M R))).adj L₁ L₂) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have k0 := kg_sG K (kg_at (kr_varG K X hM) hR) fun _ => zero_le_one
  have s1 := smC_w hb hV hV' k0 h₁ h₂ 0 (wL_ok (N := N) hχ hR).1 (wL_ok hχ hR).2 a
  have kc := kg_comD K X hχ hM hR
  have s2 := smC_line hb hV hV' kc h₁ h₂ 0 (du_comD K X hχ hM hR) a
  have s3 := smC_line hb hV hV' kc.adj h₁ h₂ 0 (du_comD_adj K X hχ hM hR) a
  set ψ := chiR χ R
  set D := sG (varG K X (M R))
  set κ := sG (comD K X χ R (M R))
  have s1' : SmC K.b a w1 fun s => wL K.b ψ (fun r => (s r).1) • (V22 V V' s * L3 D L₁ L₂ s) := by
    refine Eq.mp (congrArg Sm (funext fun s => ?_)) s1
    show _ = if _ then (1 : ℝ) • _ else _
    rw [one_smul]
  have e : (fun s => V22 V V' s * L3 (sG (varG K X (cutM K χ R (M R)))) L₁ L₂ s) =
      fun s => wL K.b ψ (fun r => (s r).1) • (V22 V V' s * L3 D L₁ L₂ s) + (V22 V V' s * L3 κ L₁ L₂ s + V22 V V' s * L3 κ.adj L₁ L₂ s) := by
    funext s
    unfold L3
    rw [lin_varG_cut]
    show _ * ((wL K.b ψ (fun r => (s r).1) • _ + _) * _ * _) = _
    simp only [smul_T3]
    ring
  unfold Two
  rw [e]
  refine ⟨smC_add s1' (smC_add s2 s3), ?_⟩
  rw [CG_add s1' (smC_add s2 s3), CG_add s2 s3]
  refine congrArg (· + _) (tsum_congr fun s => ?_)
  show (if _ then (1 : ℝ) • _ else _) = _
  rw [one_smul]

include hχ hM hR hV hV' h₀ h₂ in
/-- **The graph of (e.var) with the line `δ𝒩`.** -/
theorem dline_E (a : I6) : SmC K.b a w1 (fun s => V22 V V' s * L3 L₀ (sN (varN K W0 X (cutM K χ R (M R)))).adj L₂ s) ∧
    Two K.b V V' a w1 L₀ (sN (varN K W0 X (cutM K χ R (M R)))).adj L₂ =
      Two K.b V V' a (wL1 K.b (chiR χ R)) L₀ (sN (varN K W0 X (M R))).adj L₂ - Two K.b V V' a w1 L₀ (sN (comN K X W0 χ R (M R))).adj L₂ := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have k0 : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => (sN (varN K W0 X (M R))).adj :=
    (kg_sN1 K (kg_at (kr_varN K X W0 hM) hR)).adj
  have s1 := smC_w hb hV hV' h₀ k0 h₂ 1 (wL1_ok (N := N) hχ hR).1 (wL1_ok hχ hR).2 a
  have s2 := smC_line hb hV hV' h₀ (kg_comN K X W0 hχ hM hR) h₂ 1 (du_comN K X W0 hχ hM hR) a
  set ψ := chiR χ R
  set E := (sN (varN K W0 X (M R))).adj
  set κ := (sN (comN K X W0 χ R (M R))).adj
  have s1' : SmC K.b a w1 fun s => wL1 K.b ψ (fun r => (s r).1) • (V22 V V' s * L3 L₀ E L₂ s) := by
    refine Eq.mp (congrArg Sm (funext fun s => ?_)) s1
    show _ = if _ then (1 : ℝ) • _ else _
    rw [one_smul]
  have e : (fun s => V22 V V' s * L3 L₀ (sN (varN K W0 X (cutM K χ R (M R)))).adj L₂ s) =
      fun s => wL1 K.b ψ (fun r => (s r).1) • (V22 V V' s * L3 L₀ E L₂ s) - V22 V V' s * L3 L₀ κ L₂ s := by
    funext s
    unfold L3
    rw [lin_varN_cut]
    show _ * (_ * (wL1 K.b ψ (fun r => (s r).1) • _ - _) * _) = _
    simp only [smul_T3]
    ring
  unfold Two
  rw [e]
  constructor
  · exact smC_sub s1' s2
  · rw [CG_subP s1' s2]
    refine congrArg (· - _) (tsum_congr fun s => ?_)
    show (if _ then (1 : ℝ) • _ else _) = _
    rw [one_smul]

end Main

end YMFlow.M3.Proofs.Compare
