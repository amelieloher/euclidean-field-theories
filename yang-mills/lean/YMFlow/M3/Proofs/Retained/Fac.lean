module

public import YMFlow.M3.Proofs.Retained.Anch
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Lib.Graphs.XQ1

/-!
# x.retained, stage A2: the factors

The bounds of the lines `Ξ_c`, `𝒢∘`, `𝒟∘⁺` (`line_xi`, `line_gG`, `line_gN`) and of the vertices of `Φ`, `𝒲`, `𝒟` on the joint space as
factors of `Anch`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ}

/-! ## Labels as labels of joint sites -/

theorem fl_inj : Function.Injective (fl (N := N)) := fun i j h => by
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  exact Prod.ext (Sum.inl_injective h1) h2

/-! ## Lines from the decay in transport frames -/

theorem line_of_decay {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} (h : F.ExpDecay X dS dS') :
    LineD (fun i : S × LieIdx N => dS.pos i.1) (fun j : S' × LieIdx N => dS'.pos j.1) (tl F.lab) := by
  obtain ⟨C, c, hc, h⟩ := h
  obtain ⟨c', hc', B, hB, h1⟩ := n3_kernel_le (F := fun _ : Unit => F) ⟨C, c, hc, fun _ => h⟩
  refine ⟨c', hc', B, hB, 2, fun i j => (h1 () i.1 j.1 i.2 j.2 _ (.inl rfl)).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) (Real.exp_pos _).le
  have h2 := enorm4_nonneg (dS'.pos j.1)
  have h3 : (1 : ℝ) ≤ (1 + enorm4 (dS'.pos j.1)) ^ 2 := one_le_pow₀ (by linarith)
  exact le_mul_of_one_le_right (by positivity) h3

section Lines

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) (J : JointData N)

theorem mk_xi (i : JLab N) (e : FLab N) : T3.mk (xi K X J i e) = tl (XiC (J.Itil K X)).lab i e := rfl

theorem mk_gG (g g' : FLab N) : T3.mk (gG J g g') = tl J.Go.lab g g' := rfl

theorem line_xi (h : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites) :
    LineD (fun i : JLab N => ps K.b (Lib.Graphs.sJ i)) (fun e : FLab N => midpt e.1) fun i e => T3.mk (xi K X J i e) := by
  have h1 := line_of_decay h
  simp only [mk_xi]
  exact h1

theorem line_gG (h : J.Go.ExpDecay X (fineLinkSites K.b) (fineLinkSites K.b)) :
    LineD (fun g : FLab N => ps K.b (Lib.Graphs.sJ (fl g))) (fun g : FLab N => ps K.b (Lib.Graphs.sJ (fl g))) fun g g' => T3.mk (gG J g g') := by
  have h1 := line_of_decay h
  simp only [mk_gG]
  exact h1

/-- `𝒟∘*` has finite range: the products with it converge. -/
theorem nn_fineD {S : Type} (F : TKer N S (Pt ℤ)) (b : ℕ) (Y : Lie N) : NN F (fineD b Y).adj := fun p q => by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (n3_nonneg _) (n3_nonneg _)) (fun r => ?_) (nn_adj F (fineX b Y) p q)
  refine mul_le_mul_of_nonneg_left ?_ (n3_nonneg _)
  by_cases h : InCoarseZ b r.1
  · have : tl (fineD b Y).adj.lab r q = 0 := T3.ext fun n => by
      show (fineD b Y n q.1 r.1) q.2 r.2 = 0
      unfold fineD; rw [if_pos h]; rfl
    rw [this, n3_zero]; exact n3_nonneg _
  · refine le_of_eq (congrArg n3 (T3.ext fun n => ?_))
    show (fineD b Y n q.1 r.1) q.2 r.2 = Dker0 (fineX b Y) n q.1 r.1 q.2 r.2
    unfold fineD; rw [if_neg h]

/-- The entries of `𝒟∘*` near a link. -/
theorem n3_fineD_le {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (b : ℕ) (Y : Lie N) : ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
    ∀ (r : GLab N) (k : FLab N), n3 (tl (fineD b Y).adj.lab r k) ≤ C * (1 + enorm4 (midpt k.1)) ^ m := by
  obtain ⟨m, hm⟩ := decD W0.toLocalTerms W0.toLocalTerms (fineX b Y)
  obtain ⟨C, hC, h⟩ := hm 0
  refine ⟨C, hC, m, fun r k => ?_⟩
  have h1 := h k r
  rw [pow_zero, mul_one] at h1
  by_cases q : InCoarseZ b r.1
  · have : tl (fineD b Y).adj.lab r k = 0 := T3.ext fun n => by
      show (fineD b Y n k.1 r.1) k.2 r.2 = 0
      unfold fineD; rw [if_pos q]; rfl
    rw [this, n3_zero]
    have := enorm4_nonneg (midpt k.1)
    positivity
  · have : tl (fineD b Y).adj.lab r k = tl (Dker0 (fineX b Y)).lab k r := T3.ext fun n => by
      show (fineD b Y n k.1 r.1) k.2 r.2 = Dker0 (fineX b Y) n k.1 r.1 k.2 r.2
      unfold fineD; rw [if_neg q]
    rw [this]; exact h1

theorem fineD_off (b : ℕ) (Y : Lie N) {r : GLab N} {k : FLab N} (h : ¬(r.1 = k.1.1 ∨ r.1 = k.1.tgt)) :
    tl (fineD b Y).adj.lab r k = 0 := T3.ext fun n => by
  have h1 : k.1.1 ≠ r.1 := fun e => h (.inl e.symm)
  have h2 : k.1.tgt ≠ r.1 := fun e => h (.inr e.symm)
  show (fineD b Y n k.1 r.1) k.2 r.2 = 0
  unfold fineD
  rw [YMFlow.Lib.SUChart.Dker0_eq_zero _ n k.1 h1 h2, ite_self]; rfl

/-- The positions of the ends of a fine link and of the link in coarse units. -/
theorem near_fine {b : ℕ} (hb : 0 < b) (k : Link ℤ) {x : Pt ℤ} (hx : x = k.1 ∨ x = k.tgt) :
    enorm4 ((b : ℝ)⁻¹ • ptR x - (b : ℝ)⁻¹ • midpt k) ≤ 1 ∧ 1 + enorm4 (midpt k) ≤ b * (1 + enorm4 ((b : ℝ)⁻¹ • midpt k)) := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 : (0 : ℝ) < b := by linarith
  have hi : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [← smul_sub, YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 h0).le, YMFlow.Lib.Misc.enorm4_smul (inv_pos.2 h0).le]
  refine ⟨(mul_le_mul hi (YMFlow.Lib.Resolvent.enorm4_end_le hx) (enorm4_nonneg _) zero_le_one).trans (by norm_num), ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  linarith

theorem mk_gN (φ : GLab N) (k : FLab N) : T3.mk (gN K X J φ k) = tl (J.So.mul (fineD K.b X).adj).lab φ k := rfl

/-- `𝒟∘⁺` as a line. -/
theorem line_gN {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (h : J.So.ExpDecay X (finePtSites K.b) (finePtSites K.b)) :
    LineD (fun φ : GLab N => ps K.b (Lib.Graphs.sP φ)) (fun k : FLab N => ps K.b (Lib.Graphs.sJ (fl k))) fun φ k => T3.mk (gN K X J φ k) := by
  classical
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨c, hc, C, hC, M, hS⟩ := line_of_decay h
  obtain ⟨C', hC', m, hD⟩ := n3_fineD_le (N := N) W0 K.b X
  have hb0 : (0 : ℝ) ≤ K.b := Nat.cast_nonneg _
  refine ⟨c, hc, (2 * Fintype.card (LieIdx N) : ℕ) * (C * C' * 2 ^ M * (K.b : ℝ) ^ m * Real.exp c), by positivity, M + m, fun φ k => ?_⟩
  set p : Dir → ℝ := (finePtSites K.b).pos φ.1 with hp
  set q : Dir → ℝ := (K.b : ℝ)⁻¹ • midpt k.1 with hq
  show _ ≤ _ * ((1 + enorm4 p) ^ (M + m) * (1 + enorm4 q) ^ (M + m)) * Real.exp (-(c * enorm4 (p - q)))
  have hp0 := enorm4_nonneg p
  have hq0 := enorm4_nonneg q
  set s : Finset (GLab N) := ({k.1.1, k.1.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ with hs
  have term : ∀ r ∈ s, n3 (tl J.So.lab φ r * tl (fineD K.b X).adj.lab r k) ≤ C * C' * 2 ^ M * (K.b : ℝ) ^ m * Real.exp c *
      ((1 + enorm4 p) ^ (M + m) * (1 + enorm4 q) ^ (M + m)) * Real.exp (-(c * enorm4 (p - q))) := fun r hr => by
    have hx : r.1 = k.1.1 ∨ r.1 = k.1.tgt := by simpa using (Finset.mem_product.1 hr).1
    obtain ⟨n1, n2⟩ := near_fine hb k.1 hx
    set x : Dir → ℝ := (K.b : ℝ)⁻¹ • ptR r.1 with hxd
    have hx0 := enorm4_nonneg x
    have hk0 := enorm4_nonneg (midpt k.1)
    have b1 : (1 + enorm4 x) ^ M ≤ 2 ^ M * (1 + enorm4 q) ^ M := by
      rw [← mul_pow]
      have := YMFlow.Lib.Misc.enorm4_le_add x q
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have b2 : (1 + enorm4 (midpt k.1)) ^ m ≤ (K.b : ℝ) ^ m * (1 + enorm4 q) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by have := enorm4_nonneg (midpt k.1); positivity) n2 _
    have b3 : Real.exp (-(c * enorm4 (p - x))) ≤ Real.exp c * Real.exp (-(c * enorm4 (p - q))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := YMFlow.Lib.Taylor.enorm4_add_le (p - x) (x - q)
      rw [sub_add_sub_cancel] at this
      nlinarith
    have b4 : (1 + enorm4 p) ^ M ≤ (1 + enorm4 p) ^ (M + m) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
    calc _ ≤ n3 (tl J.So.lab φ r) * n3 (tl (fineD K.b X).adj.lab r k) := n3_mul_le _ _
      _ ≤ (C * ((1 + enorm4 p) ^ M * (1 + enorm4 x) ^ M) * Real.exp (-(c * enorm4 (p - x)))) * (C' * (1 + enorm4 (midpt k.1)) ^ m) :=
          mul_le_mul (hS φ r) (hD r k) (n3_nonneg _) (by positivity)
      _ ≤ (C * ((1 + enorm4 p) ^ (M + m) * (2 ^ M * (1 + enorm4 q) ^ M)) * (Real.exp c * Real.exp (-(c * enorm4 (p - q))))) *
          (C' * ((K.b : ℝ) ^ m * (1 + enorm4 q) ^ m)) := by gcongr
      _ = _ := by rw [pow_add (1 + enorm4 q)]; ring
  have e : T3.mk (gN K X J φ k) = ∑ r ∈ s, tl J.So.lab φ r * tl (fineD K.b X).adj.lab r k := by
    rw [mk_gN, (nn_fineD J.So K.b X).mul_lab]
    refine tsum_eq_sum fun r hr => ?_
    rw [fineD_off K.b X fun q => hr (Finset.mem_product.2 ⟨by simpa using q, Finset.mem_univ _⟩), mul_zero]
  have hcard : s.card ≤ 2 * Fintype.card (LieIdx N) := by
    rw [hs, Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  show n3 (T3.mk (gN K X J φ k)) ≤ _
  rw [e]
  refine (n3_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ term).trans ?_)
  rw [nsmul_eq_mul]
  have hc' : (s.card : ℝ) ≤ (2 * Fintype.card (LieIdx N) : ℕ) := by exact_mod_cast hcard
  calc _ ≤ ((2 * Fintype.card (LieIdx N) : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end Lines

/-! ## Vertices -/

section Verts

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {ι : Type}

theorem att_phi {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) {m : ℕ} (cfg : ι → Fin (m + 1) → JLab N) (r₀ : Fin (m + 1)) :
    Att (fun i => ps K.b (Lib.Graphs.sJ (cfg i r₀))) (Set.range fun r i => ps K.b (Lib.Graphs.sJ (cfg i r))) fun i => T3.mk (jointPhiVert K W0 X (cfg i)) :=
  have hb := YMFlow.Lib.Misc.K_b_pos K
  att_vert (vok_jointPhiVert K X W0 m) (sok_jointLink hb) (finCell_jointLink hb) cfg r₀

theorem att_W {c : ℝ} {Cj : ℕ → ℝ} (W1 : LocalAction N c Cj) (H : HaarChart N) {m : ℕ} (cfg : ι → Fin (m + 1) → JLab N) (r₀ : Fin (m + 1)) :
    Att (fun i => ps K.b (Lib.Graphs.sJ (cfg i r₀))) (Set.range fun r i => ps K.b (Lib.Graphs.sJ (cfg i r))) fun i => T3.mk (jointWVert K W1 H X (cfg i)) :=
  have hb := YMFlow.Lib.Misc.K_b_pos K
  att_vert (vok_jointWVert X H K W1 m) (sok_jointLink hb) (finCell_jointLink hb) cfg r₀

/-- The slots of `𝒟_{is}(k,φ)`: the value, the gauge label, the derivatives. -/
def dcfg {l : ℕ} (is : Fin l → JLab N) (k : FLab N) (φ : GLab N) : Fin (l + 2) → JSlot N :=
  Fin.cons (Lib.Graphs.sJ (fl k)) (Fin.cons (Lib.Graphs.sP φ) fun r => Lib.Graphs.sJ (is r))

theorem att_D {l : ℕ} (is : ι → Fin l → JLab N) (k : ι → FLab N) (φ : ι → GLab N) (r₀ : Fin (l + 2)) :
    Att (fun i => ps K.b (dcfg (is i) (k i) (φ i) r₀)) (Set.range fun r i => ps K.b (dcfg (is i) (k i) (φ i) r))
      fun i => T3.mk (dF K X (is i) (k i) (φ i)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have h := att_vert (vok_jointDVert hb X l) (sok_jointSite hb) (finCell_jointSite hb) (fun i => dcfg (is i) (k i) (φ i)) r₀
  have e : (fun i => T3.mk (dF K X (is i) (k i) (φ i))) = fun i => T3.mk (jointDVert K.b X (dcfg (is i) (k i) (φ i))) :=
    funext fun i => congrArg T3.mk (funext fun n =>
      (jointDVert_cons (b := K.b) X (Sum.inl (k i).1) (φ i).1 (k i).2 (φ i).2 (is i) n).symm)
  rw [e]
  exact h

end Verts

end YMFlow.M3.Proofs.Retained
