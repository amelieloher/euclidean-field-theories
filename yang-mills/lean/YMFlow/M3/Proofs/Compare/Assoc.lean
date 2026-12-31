module

public import YMFlow.M3.Proofs.Compare.Kfq
public import YMFlow.Lib.Resolvent.RX1

/-!
# l.compare: products of exponentially decaying kernels

For kernels whose matrices over the joint slots decay exponentially (`ED`): the products converge absolutely, decay,
and are associative; sums and differences decay.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {S₁ S₂ S₃ S₄ : Type} {j₁ : S₁ → JSite} {j₂ : S₂ → JSite} {j₃ : S₃ → JSite}
  {j₄ : S₄ → JSite}

theorem nn_ed (hb : 0 < b) {A B : Mx N} (hA : ED b A) (hB : ED b B) (x z : JSlot N) :
    Summable fun y => n3 (A x y) * n3 (B y z) :=
  nn_gg_ll (isWt_J hb) (isWt_J hb) (isWt_J hb) (hA.ll.gg (isWt_J hb) (isWt_J hb)) hB.ll x z

theorem emb_mul_ed (hb : 0 < b) (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂)
    (h₃ : Function.Injective j₃) {F : TKer N S₁ S₂} {G : TKer N S₂ S₃} (hF : ED b (emb j₁ j₂ F))
    (hG : ED b (emb j₂ j₃ G)) : mm (emb j₁ j₂ F) (emb j₂ j₃ G) = emb j₁ j₃ (F.mul G) ∧ ED b (emb j₁ j₃ (F.mul G)) := by
  have e := emb_mul h₁ h₂ h₃ (nn_ed hb hF hG)
  exact ⟨e, e ▸ hF.mm hb hG⟩

theorem emb_inj (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂) {F F' : TKer N S₁ S₂}
    (h : emb j₁ j₂ F = emb j₁ j₂ F') : F = F' :=
  YMFlow.Lib.Resolvent.ext_lab (funext fun p => funext fun q => by
    rw [← emb_at h₁ h₂ F p.1 p.2 q.1 q.2, h, emb_at h₁ h₂ F' p.1 p.2 q.1 q.2])

theorem mulSummable_ed (hb : 0 < b) (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂)
    (h₃ : Function.Injective j₃) {F : TKer N S₁ S₂} {G : TKer N S₂ S₃} (hF : ED b (emb j₁ j₂ F))
    (hG : ED b (emb j₂ j₃ G)) : F.MulSummable G := by
  have hi : Function.Injective fun r : S₂ × LieIdx N => ((j₂ r.1, r.2) : JSlot N) := fun r r' e =>
    Prod.ext (h₂ (Prod.mk.inj e).1) (Prod.mk.inj e).2
  refine NN.mulSummable fun p q => ((nn_ed hb hF hG (j₁ p.1, p.2) (j₃ q.1, q.2)).comp_injective hi).congr fun r => ?_
  exact congrArg₂ (fun a c => n3 a * n3 c) (emb_at h₁ h₂ F p.1 p.2 r.1 r.2) (emb_at h₂ h₃ G r.1 r.2 q.1 q.2)

/-- **Associativity** of products of decaying kernels. -/
theorem assoc_ed (hb : 0 < b) (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂)
    (h₃ : Function.Injective j₃) (h₄ : Function.Injective j₄) {F : TKer N S₁ S₂} {G : TKer N S₂ S₃}
    {H : TKer N S₃ S₄} (hF : ED b (emb j₁ j₂ F)) (hG : ED b (emb j₂ j₃ G)) (hH : ED b (emb j₃ j₄ H)) :
    (F.mul G).mul H = F.mul (G.mul H) := by
  obtain ⟨e1, hFG⟩ := emb_mul_ed hb h₁ h₂ h₃ hF hG
  obtain ⟨e2, hGH⟩ := emb_mul_ed hb h₂ h₃ h₄ hG hH
  obtain ⟨e3, -⟩ := emb_mul_ed hb h₁ h₃ h₄ hFG hH
  obtain ⟨e4, -⟩ := emb_mul_ed hb h₁ h₂ h₄ hF hGH
  refine emb_inj h₁ h₄ ?_
  rw [← e3, ← e4, ← e1, ← e2]
  have w := isWt_J (N := N) hb
  exact assoc_gld w w w w (hF.ll.gg w w) hG.ll hH.ll

theorem ED.add {A B : Mx N} (hA : ED b A) (hB : ED b B) : ED b fun x y => A x y + B x y := by
  obtain ⟨c₁, hc₁, C₁, hC₁, K₁, h₁⟩ := hA
  obtain ⟨c₂, hc₂, C₂, hC₂, K₂, h₂⟩ := hB
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, by positivity, K₁ + K₂, fun x y => ?_⟩
  have hw : 1 ≤ wJ (N := N) b x := wS_one_le _ x
  have e0 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)
  set d := enorm4 ((jointSiteSites b).pos x.1 - (jointSiteSites b).pos y.1)
  have m1 : Real.exp (-(c₁ * d)) ≤ Real.exp (-(min c₁ c₂ * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) e0))
  have m2 : Real.exp (-(c₂ * d)) ≤ Real.exp (-(min c₁ c₂ * d)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) e0))
  have p1 : wJ (N := N) b x ^ K₁ ≤ wJ b x ^ (K₁ + K₂) := pow_le_pow_right₀ hw (Nat.le_add_right _ _)
  have p2 : wJ (N := N) b x ^ K₂ ≤ wJ b x ^ (K₁ + K₂) := pow_le_pow_right₀ hw (Nat.le_add_left _ _)
  have q1 := h₁ x y
  have q2 := h₂ x y
  have ex := Real.exp_pos (-(min c₁ c₂ * d))
  have w0 : 0 ≤ wJ (N := N) b x ^ K₁ := pow_nonneg (by linarith) _
  have w0' : 0 ≤ wJ (N := N) b x ^ K₂ := pow_nonneg (by linarith) _
  calc n3 (A x y + B x y) ≤ n3 (A x y) + n3 (B x y) := n3_add_le _ _
    _ ≤ C₁ * wJ b x ^ (K₁ + K₂) * Real.exp (-(min c₁ c₂ * d)) + C₂ * wJ b x ^ (K₁ + K₂) * Real.exp (-(min c₁ c₂ * d)) := by
        gcongr
        · exact q1.trans (mul_le_mul (mul_le_mul_of_nonneg_left p1 hC₁) m1 (Real.exp_pos _).le (by positivity))
        · exact q2.trans (mul_le_mul (mul_le_mul_of_nonneg_left p2 hC₂) m2 (Real.exp_pos _).le (by positivity))
    _ = _ := by ring

theorem ED.neg {A : Mx N} (hA : ED b A) : ED b fun x y => -A x y := by
  obtain ⟨c, hc, C, hC, K, h⟩ := hA
  exact ⟨c, hc, C, hC, K, fun x y => by rw [n3_neg]; exact h x y⟩

theorem ED.sub {A B : Mx N} (hA : ED b A) (hB : ED b B) : ED b fun x y => A x y - B x y := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

theorem ed_emb_sub (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂) {F G : TKer N S₁ S₂}
    (hF : ED b (emb j₁ j₂ F)) (hG : ED b (emb j₁ j₂ G)) : ED b (emb j₁ j₂ (F - G)) := by
  rw [← emb_sub h₁ h₂]; exact hF.sub hG

theorem ed_emb_adj (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂) {F : TKer N S₁ S₂}
    (hF : ED b (emb j₁ j₂ F)) : ED b (emb j₂ j₁ F.adj) := by
  rw [← emb_tp h₁ h₂]; exact hF.tp

end YMFlow.M3.Proofs.Compare
