module

public import YMFlow.M3.Proofs.Compare.Dline
public import YMFlow.M3.Proofs.Compare.Fd

/-!
# l.compare: the derivative of `𝒱_R` at a fixed `R` (Step 4, B:732-747)

The difference of (e.functional)' along `(δ𝒢, δ𝒩)` and of (e.var) along the cut variations is the sum of the differences of the local graphs,
of two graphs with a difference of weights, and of three graphs with a commutator line (`dv_id`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The difference of the weights of the lines `0` and `1`. -/
@[expose] def wE (b : ℕ) (ψ : (Dir → ℝ) → ℝ) (s : I6 → JSite) : ℝ := wL b ψ s - wL1 b ψ s

/-- The vertex `𝒟_i` with the slots `(k, i, φ)`. -/
@[expose] def gW1 (b : ℕ) (X : Lie N) (s : Fin 3 → JSlot N) : T3 := gV1 b X fun r => s (Equiv.swap 0 1 r)

/-- The vertex `𝒟_i` with the slots `(φ, i, k)`. -/
@[expose] def gW2 (b : ℕ) (X : Lie N) (s : Fin 3 → JSlot N) : T3 := gV2 b X fun r => s (Equiv.swap 0 1 r)

section Main

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

theorem vok_gW1 : VOk X (jointSiteSites K.b) fun _ : Unit => gW1 (N := N) K.b X := (vok_gV1 K X).perm (Equiv.swap 0 1)

theorem vok_gW2 : VOk X (jointSiteSites K.b) fun _ : Unit => gW2 (N := N) K.b X := (vok_gV2 K X).perm (Equiv.swap 0 1)

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ) {M : ℝ → TKer N (Pt ℤ) JLink} (hM : KR (finePtSites K.b) (jointLinkSites K.b) M) {R : ℝ} (hR : 2 ≤ R)
  {G D : TKer N JLink JLink} {Nk E : TKer N (Pt ℤ) JLink}
  (hG : KJ K.b (fun _ : Unit => 1) fun _ => G) (hN : KP K.b (fun _ : Unit => 1) fun _ => Nk)
  (hD : KJ K.b (fun _ : Unit => 1) fun _ => D) (hE : KP K.b (fun _ : Unit => 1) fun _ => E)
  (cG : Cv X (jointSiteSites K.b) (lin (sG G))) (cN : Cv X (jointSiteSites K.b) (lin (sN Nk)))
  (cD : Cv X (jointSiteSites K.b) (lin (sG D))) (cE : Cv X (jointSiteSites K.b) (lin (sN E)))
  (sGa : G.adj = G) (cM : (M R).CommMagnetic X (finePtSites K.b) (jointLinkSites K.b))

theorem sG_adj (A : TKer N JLink JLink) : sG A.adj = (sG A).adj := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sG, sblk, TKer.adj]

include hχ hR hG hD cG cD in
/-- The three cubic graphs of the derivative are equal. -/
theorem cub_sum : Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG D) (sG G) (sG G) +
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG D) (sG G) +
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG G) (sG D) =
    (3 : ℝ) • Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG D) (sG G) (sG G) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vv := vok_vP K X W0 2
  have kG := kg_sG K hG fun _ => zero_le_one
  have kD := kg_sG K hD fun _ => zero_le_one
  have mv := fun r => two_move_w hb vv vv kD kG kG 0 (wC_ok (N := N) hχ hR).1 (wC_ok hχ hR).2 (winv_wC hb _) cD cG cG r (.inl 0)
  have p := fun (σ : Equiv.Perm (Fin 3)) a L => cub_perm (b := K.b) (vP_perm K X W0 2) σ a (wC K.b (chiR χ R)) L
  have e1 := p (Equiv.swap 0 1) (.inl 1) ![sG G, sG D, sG G]
  have e2 := p (Equiv.swap 0 2) (.inl 2) ![sG G, sG G, sG D]
  rw [wC_perm] at e1 e2
  have e1' : Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG D) (sG G) = _ := e1.trans (mv (.inl 1))
  have e2' : Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) (wC K.b (chiR χ R)) (sG G) (sG G) (sG D) = _ := e2.trans (mv (.inl 2))
  rw [e1', e2']
  module

include hχ hM hR hG cG sGa cM in
/-- The commutator and its adjoint give the same cubic graph. -/
theorem cub_kap : Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) w1 (sG (comD K X χ R (M R))) (sG G) (sG G) +
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) w1 (sG (comD K X χ R (M R))).adj (sG G) (sG G) =
    (2 : ℝ) • CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2) (fun e z => lin (sG (comD K X χ R (M R))) ![e, z]) (sG G) (sG G)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vv := vok_vP K X W0 2
  have kG := kg_sG K hG fun _ => zero_le_one
  have mv := fun r => two_move hb vv vv (kg_comD K X hχ hM hR) kG kG (cv_comD K X hχ hM hR cM) cG cG 0 (du_comD K X hχ hM hR) r (.inl 1)
  have ga : (sG G).adj = sG G := by rw [← sG_adj, sGa]
  have e : Two K.b (vP K X W0 2) (vP K X W0 2) (.inl 0) w1 (sG (comD K X χ R (M R))).adj (sG G) (sG G) =
      Two K.b (vP K X W0 2) (vP K X W0 2) (.inr 0) w1 (sG (comD K X χ R (M R))) (sG G).adj (sG G).adj := two_swap _ _ _ _ _ _ _
  rw [e, ga, mv (.inl 0), mv (.inr 0)]
  exact (two_smul ℝ _).symm

include hχ hM hR hN cN cM in
/-- The commutator and its adjoint give the same ghost graph. -/
theorem gh_kap : Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) w1 (sG (comD K X χ R (M R))) (sN Nk).adj (sN Nk) +
      Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) w1 (sG (comD K X χ R (M R))).adj (sN Nk).adj (sN Nk) =
    (2 : ℝ) • CG K.b (.inl 1) w1 (T2 (gV1 K.b X) (gV2 K.b X) (fun e z => lin (sG (comD K X χ R (M R))) ![e, z]) (sN Nk).adj (sN Nk)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have kN := kg_sN1 K hN
  have mv := fun r => two_move hb (vok_gV1 K X) (vok_gV2 K X) (kg_comD K X hχ hM hR) kN.adj kN (cv_comD K X hχ hM hR cM) (cv_adj cN) cN 0
    (du_comD K X hχ hM hR) r (.inl 1)
  have e : Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) w1 (sG (comD K X χ R (M R))).adj (sN Nk).adj (sN Nk) =
      Two K.b (gV1 K.b X) (gV2 K.b X) (.inr 0) w1 (sG (comD K X χ R (M R))) (sN Nk).adj (sN Nk) :=
    gh_ref (N := N) (b := K.b) (X := X) (.inl 0) w1 (sG (comD K X χ R (M R))).adj (sN Nk).adj (sN Nk)
  rw [e, mv (.inl 0), mv (.inr 0)]
  exact (two_smul ℝ _).symm

include hχ hR hG hN hE cG cN cE sGa in
/-- The two ghost graphs with the line `δ𝒩` are equal. -/
theorem gh_E : Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN Nk).adj (sN E) =
    Two K.b (gV1 K.b X) (gV2 K.b X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN E).adj (sN Nk) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have kN := kg_sN1 K hN
  have kE := kg_sN1 K hE
  have kG := kg_sG K hG fun _ => zero_le_one
  have ga : (sG G).adj = sG G := by rw [← sG_adj, sGa]
  have e := gh_ref (N := N) (b := K.b) (X := X) (.inl 0) (wL K.b (chiR χ R)) (sG G) (sN Nk).adj (sN E)
  have ew : (fun s : I6 → JSite => wL K.b (chiR χ R) fun r => s (r.map (Equiv.swap 1 2) (Equiv.swap 1 2)).swap) = wL K.b (chiR χ R) :=
    funext fun s => chiR_even χ R _ _
  rw [ew, ga] at e
  exact e.trans (two_move_w hb (vok_gV1 K X) (vok_gV2 K X) kG kE.adj kN 0 (wL_ok (N := N) hχ hR).1 (wL_ok hχ hR).2 (winv_wL hb _) cG
    (cv_adj cE) cN (.inr 0) (.inl 0))

include hχ hM hR hG hN cG cN cM in
/-- The ghost graph with the commutator of `𝒦`, with the composed line first. -/
theorem gh_F : Two K.b (gV1 K.b X) (gV2 K.b X) (.inr 1) w1 (sG G) (sN (comN K X W0 χ R (M R))).adj (sN Nk) =
    CG K.b (.inl 1) w1 (T2 (gW1 K.b X) (gW2 K.b X) (fun e z => lin (sN (comN K X W0 χ R (M R))).adj ![e, z]) (sG G) (sN Nk)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have kN := kg_sN1 K hN
  have kG := kg_sG K hG fun _ => zero_le_one
  have e := two_perm (N := N) (b := K.b) (Equiv.swap 0 1) (gV1 K.b X) (gV2 K.b X) (.inr 0) w1 ![sG G, (sN (comN K X W0 χ R (M R))).adj, sN Nk]
  exact e.trans (two_move hb (vok_gW1 K X) (vok_gW2 K X) (kg_comN K X W0 hχ hM hR) kG kN (cv_comN K X W0 hχ hM hR cM) cG cN 0
    (du_comN K X W0 hχ hM hR) (.inr 0) (.inl 1))

end Main

end YMFlow.M3.Proofs.Compare
