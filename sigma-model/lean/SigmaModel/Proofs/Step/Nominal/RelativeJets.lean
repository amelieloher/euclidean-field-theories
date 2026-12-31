module

public import SigmaModel.Proofs.Tools.SpinJet.Relative

/-! Relative tangent and product jets used in NominalTerms (L2086–L2089). -/

public section

namespace SigmaModel.Tools

private theorem tang_as_chord {n : ℕ} (e v : Sph n) :
    tang (e : Amb n) (v : Amb n) =
      ((v : Amb n) - e) - inner ℝ (e : Amb n) ((v : Amb n) - e) • (e : Amb n) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  simp only [tang, inner_sub_right, he, sub_smul, one_smul]
  abel

/-- A relative tangential component has a jet bound proportional to its chord
and the allowed generator size. -/
theorem relative_tang_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x y : G) (u B : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → ‖(V y : Amb n) - V x‖ ≤ B →
      JetAt r u (fun q => tang (q x : Amb n) (q y : Amb n)) V (C * B) := by
  obtain ⟨D, hD, hrel⟩ := relative_spin_bound n r
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  let C := 2 * D * (1 + Q ^ 2 * D ^ 2)
  have hC : 1 ≤ C := by
    dsimp [C]
    have h : 1 ≤ 1 + Q ^ 2 * D ^ 2 := le_add_of_nonneg_right (by positivity)
    nlinarith only [hD, h, mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr h)]
  refine ⟨C, hC, ?_⟩
  intro G V x y u B hu hu1 huB hch
  have hx : JetAt r u (fun v : Config G n => (v x : Amb n)) V D := by
    simpa only [sub_zero, mul_one] using hrel G V x 0 u 1 hu hu1 hu1 (by simp)
  have h₁ := hrel G V y (V x : Amb n) u B hu hu1 huB hch
  have h₂ := hrel G V x (V x : Amb n) u B hu hu1 huB (by
    simpa only [sub_self, norm_zero] using hu.trans huB)
  have hd : JetAt r u (fun v : Config G n => (v y : Amb n) - v x)
      V (2 * D * B) := by
    convert jetAt_sub h₁ h₂ using 1
    · funext v
      abel
    · ring
  have hi := jetAt_inner hx hd
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Amb n →L[ℝ] Amb n)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have ht := jetAt_sub hd (jetAt_bilinear _ hL hi hx)
  simp only [tang_as_chord]
  convert ht using 1
  dsimp [C, Q]
  ring

/-- Finite products of output-spin jets, retaining one factor per individual budget. -/
theorem spin_jet_prod {G ι : Type} {n r : ℕ} {u B : ℝ}
    {V : Config G n} (S : Finset ι) (f : ι → Config G n → ℝ) (_hB : 0 ≤ B)
    (h : ∀ i ∈ S, JetAt r u (f i) V B) :
    JetAt r u (fun q => ∏ i ∈ S, f i q) V
      ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B) ^ S.card) := by
  classical
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  induction S using Finset.induction_on with
  | empty => simpa using (jetAt_const (G := G) (r := r) (u := u) (V := V) (1 : ℝ))
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    convert jetAt_mul h₁ h₂ using 1
    rw [pow_succ']

end SigmaModel.Tools
