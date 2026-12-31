module

public import YMFlow.M3.Proofs.Compare.Kap

/-!
# l.compare: the three commutators of (e.var) with the cutoff

The kernels `χ_R(𝒟ℳ) - 𝒟(χ_Rℳ)` (`comD`) and `χ_R(ℳ𝒦) - (χ_Rℳ)𝒦` (`comN`) as composed lines, and the line of `𝓘₀ℳ_c`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

theorem lin_sG_cut (ψ : (Dir → ℝ) → ℝ) (G : TKer N JLink JLink) (x y : JSlot N) :
    lin (sG (G.cutoff (jointLinkSites b) (jointLinkSites b) ψ)) ![x, y] =
      ψ ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1) • lin (sG G) ![x, y] := by
  rcases x with ⟨x | x, α⟩ <;> rcases y with ⟨y | y, β⟩
  · rfl
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm

theorem lin_sN_cut (ψ : (Dir → ℝ) → ℝ) (M : TKer N (Pt ℤ) JLink) (x y : JSlot N) :
    lin (sN (M.cutoff (finePtSites b) (jointLinkSites b) ψ)) ![x, y] =
      ψ ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1) • lin (sN M) ![x, y] := by
  rcases x with ⟨x | x, α⟩ <;> rcases y with ⟨y | y, β⟩
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm
  · rfl
  · exact (smul_zero _).symm

/-- A cutoff keeps the polynomial growth. -/
theorem kg_cut {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (h : KG dS dS' (fun _ : Unit => 1) fun _ => F)
    {ψ : (Dir → ℝ) → ℝ} (hψ : ∀ y, |ψ y| ≤ 1) : KG dS dS' (fun _ : Unit => 1) fun _ => F.cutoff dS dS' ψ := by
  obtain ⟨C, hC, K, h⟩ := h
  refine ⟨C, hC, K, fun i n s s' α β => ?_⟩
  show |ψ _ * F n s s' α β| ≤ _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hψ _)).trans (h i n s s' α β)

theorem chiR_even (χ : ℝ → ℝ) (R : ℝ) (x y : Dir → ℝ) : chiR χ R (x - y) = chiR χ R (y - x) := by
  unfold chiR
  rw [YMFlow.Lib.Misc.esq_eq_sq, YMFlow.Lib.Misc.esq_eq_sq, YMFlow.Lib.Misc.enorm4_sub_comm]

section Joint

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (χ : ℝ → ℝ) (R : ℝ)
  (M : TKer N (Pt ℤ) JLink)

/-- `χ_R(𝒟ℳ) - 𝒟(χ_Rℳ)`. -/
@[expose] def comD : TKer N JLink JLink :=
  ((jointDker K.b X (l := 0) ![]).mul M).cutoff (jointLinkSites K.b) (jointLinkSites K.b) (chiR χ R) -
    (jointDker K.b X (l := 0) ![]).mul (cutM K χ R M)

/-- `χ_R(ℳ𝒦) - (χ_Rℳ)𝒦`. -/
@[expose] def comN : TKer N (Pt ℤ) JLink :=
  (varN K W0 X M).cutoff (finePtSites K.b) (jointLinkSites K.b) (chiR χ R) - varN K W0 X (cutM K χ R M)

variable {χ M} (hχ : IsCutoff χ) (hM : KP K.b (fun _ : Unit => 1) fun _ => M)

include hM in
theorem kg_sN1 : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => sN M := kg_sN K hM fun _ => zero_le_one

include hM in
/-- The entries of `𝒟ℳ`. -/
theorem lin_DM (e z : JSlot N) : lin (sG ((jointDker K.b X (l := 0) ![]).mul M)) ![e, z] =
    ∑' x, vD K.b X 0 ![e, x] * lin (sN M) ![x, z] := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h : ∀ x z, Summable fun y => n3 (emb Sum.inl Sum.inr (jointDker K.b X (l := 0) ![]) x y) * n3 (emb Sum.inr Sum.inl M y z) := fun x z =>
    (nn_lin hb (vok_vD K X 0) (kg_sN1 K hM) x z).congr fun y => by rw [dK_emb, lin_sN_emb]
  rw [lin_sG_emb, ← emb_mul Sum.inl_injective Sum.inr_injective Sum.inl_injective h]
  exact tsum_congr fun x => by rw [dK_emb, lin_sN_emb]

include hM in
/-- The entries of `ℳ𝒦`. -/
theorem lin_MK (x z : JSlot N) : lin (sN (varN K W0 X M)) ![x, z] = ∑' j, vP K X W0 1 ![z, j] * lin (sN M).adj ![j, x] := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hk : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => (sN M).adj := (kg_sN1 K hM).adj
  have hs : ∀ j z : JSlot N, vP K X W0 1 ![z, j] = vP K X W0 1 ![j, z] := fun j z =>
    (congrArg (vP K X W0 1) (funext fun r => by fin_cases r <;> rfl)).trans (vP_perm K X W0 1 (Equiv.swap 0 1) ![j, z])
  have h : ∀ x z, Summable fun y => n3 (emb Sum.inr Sum.inl M x y) * n3 (emb Sum.inl Sum.inl (jointKker K W0 X) y z) := fun x z =>
    (nn_lin hb (vok_vP K X W0 1) hk z x).congr fun y => by rw [mul_comm, hs, kK_emb, lin_adj, lin_sN_emb]
  rw [lin_sN_emb, varN, ← emb_mul Sum.inr_injective Sum.inl_injective Sum.inl_injective h]
  exact tsum_congr fun j => by rw [hs, kK_emb, lin_adj, lin_sN_emb, mul_comm]

include hχ hM in
/-- **The commutator `χ_R(𝒟ℳ) - 𝒟(χ_Rℳ)` as a composed line**, through any decomposition `J₂ m` of the line of `ℳ`. -/
theorem comD_kap {J₂ : (Fin 2 → JSlot N) → T3} {m : TKer N JSite JSite} (h₂ : VOk X (jointSiteSites K.b) fun _ : Unit => J₂)
    (hm : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => m)
    (hm' : ∀ x z, ∑' y, J₂ ![x, y] * lin m ![y, z] = lin (sN M) ![x, z]) (e z : JSlot N) :
    lin (sG (comD K X χ R M)) ![e, z] = kap (thA K.b χ R) (vD K.b X 0) J₂ m e z := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [kap_comm hb hχ (vok_vD K X 0) h₂ hm (kg_sN1 K hM) hm' R e z, comD, sG_sub, lin_sub, lin_sG_cut, lin_DM K X hM, cutM,
    lin_DM K X (kg_cut hM (YMFlow.Lib.Misc.chiR_abs hχ R))]
  refine congrArg _ (tsum_congr fun x => ?_)
  rw [lin_sN_cut]

include hχ hM in
/-- **The adjoint of the commutator `χ_R(ℳ𝒦) - (χ_Rℳ)𝒦` as a composed line.** -/
theorem comN_kap (e z : JSlot N) :
    lin (sN (comN K X W0 χ R M)).adj ![e, z] = kap (thA K.b χ R) (vP K X W0 1) idK (sN M).adj e z := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hk : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => (sN M).adj := (kg_sN1 K hM).adj
  rw [kap_comm hb hχ (vok_vP K X W0 1) (vok_idK hb X) hk hk (idK_sum _) R e z, lin_adj, comN, sN_sub, lin_sub, lin_sN_cut,
    lin_MK K X W0 hM, cutM, lin_MK K X W0 (kg_cut hM (YMFlow.Lib.Misc.chiR_abs hχ R)), chiR_even χ R ((jointSiteSites K.b).pos e.1)]
  refine congrArg _ (tsum_congr fun x => ?_)
  rw [lin_adj, lin_sN_cut, lin_adj, chiR_even χ R ((jointSiteSites K.b).pos x.1)]

end Joint

/-! ## The line of `𝓘₀ℳ_c` -/

section Mc

variable {ε : ℝ} (K : Construction N ε) {X : Lie N} {Mc : ℝ → TKer N (Pt ℤ) JLink} {Fn : FnT N} {C : ℝ} {Cq A : ℕ → ℝ}

theorem mcL_emb (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) {R : ℝ} (hR : 2 ≤ R) (y z : JSlot N) (hy : ∃ s, jcp b s = y.1) :
    lin (mcL b X Mc Fn (fun _ _ => 1) R) ![y, z] = emb (jcp b) Sum.inl (Mc R) y z := by
  obtain ⟨s, hs⟩ := hy
  obtain ⟨y, α⟩ := y
  obtain rfl : jcp b s = y := hs
  rcases z with ⟨z | z, β⟩
  · rw [emb_at (jcp_inj hb) Sum.inl_injective]
    exact (mcL_at hb h _ hR s z α β).trans (one_smul ℝ _)
  · rw [emb_off_r _ _ (by rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs)]
    exact mcL_zero b X Mc Fn _ R _ _ (Or.inr ⟨z, rfl⟩)

/-- **The line of `𝓘₀ℳ_c`** is `𝓘₀` followed by the line of `ℳ_c`. -/
theorem lin_IM (h : McOk K.b X Mc Fn C Cq A) {R : ℝ} (hR : 2 ≤ R)
    (hk : KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => mcL K.b X Mc Fn (fun _ _ => 1) R) (x z : JSlot N) :
    ∑' y, i0K K X ![x, y] * lin (mcL K.b X Mc Fn (fun _ _ => 1) R) ![y, z] = lin (sN ((IzeroKer K X).mul (Mc R))) ![x, z] := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have e : ∀ x y z : JSlot N, emb Sum.inr (jcp K.b) (IzeroKer K X) x y * emb (jcp K.b) Sum.inl (Mc R) y z =
      i0K K X ![x, y] * lin (mcL K.b X Mc Fn (fun _ _ => 1) R) ![y, z] := fun x y z => by
    by_cases q : ∃ s, jcp K.b s = y.1
    · rw [mcL_emb hb h hR y z q]; rfl
    · have e0 : i0K K X ![x, y] = 0 := emb_off_r (j := Sum.inr) (j' := jcp K.b) (IzeroKer K X) x q
      rw [e0, zero_mul, emb_off_r _ _ q, zero_mul]
  have hs : ∀ x z, Summable fun y => n3 (emb Sum.inr (jcp K.b) (IzeroKer K X) x y) * n3 (emb (jcp K.b) Sum.inl (Mc R) y z) := fun x z =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (n3_nonneg _) (n3_nonneg _)) (fun y => by
      by_cases q : ∃ s, jcp K.b s = y.1
      · rw [← mcL_emb hb h hR y z q]; exact le_rfl
      · rw [emb_off_r _ _ q, n3_zero, zero_mul]
        exact mul_nonneg (n3_nonneg _) (n3_nonneg _)) (nn_lin hb (vok_i0K K X) hk x z)
  rw [lin_sN_emb, ← emb_mul Sum.inr_injective (jcp_inj hb) Sum.inl_injective hs]
  exact tsum_congr fun y => (e x y z).symm

end Mc

end YMFlow.M3.Proofs.Compare
