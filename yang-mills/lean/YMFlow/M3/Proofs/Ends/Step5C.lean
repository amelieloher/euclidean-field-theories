module

public import YMFlow.M3.Proofs.Ends.Step5B
public import YMFlow.M3.Proofs.Ends.NineSum
public import YMFlow.M3.Proofs.Ends.Site

/-!
# l.ends, helper: Step 5, the theorem (B:616-648)

The cubic graph whose lines are dressed by `Ξ`: moving the cutoff from the slots to the retained labels costs an error `O(R⁻¹(1 + log R)^C)` (`step5`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ} {X : Lie N} {V : (Fin 3 → JLab N) → T3} {L : (Fin 2 → JLab N) → T3}
  {ι : Link ℤ → JLink} {dR : SiteData (Link ℤ)} {rT : STyp → Prop} {F : ℝ → TKer N (Link ℤ) (Link ℤ)}

/-- A bound on `[2,4)` and an error bound on `[4,∞)`. -/
theorem err_glue {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ R, 2 ≤ R → R < 4 → |f R| ≤ B) (h' : ∃ C, ∀ R, 4 ≤ R → |f R| ≤ errR C R) :
    ∃ C, ∀ R, 2 ≤ R → |f R| ≤ errR C R := by
  obtain ⟨C, h'⟩ := h'
  have h0 : 0 ≤ max C (4 * B) := le_max_of_le_right (by positivity)
  refine ⟨max C (4 * B), fun R hR => ?_⟩
  rcases lt_or_ge R 4 with q | q
  · refine (h R hR q).trans (le_trans ?_ (errR_mono hR h0 (le_max_right _ _)))
    have hl := Real.one_le_rpow (Lib.Taylor.one_le_one_add_log hR) (by positivity : 0 ≤ 4 * B)
    have hi : 1 / 4 ≤ R⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) q.le
    unfold errR
    calc B = 4 * B * (1 / 4) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hl zero_le_one (by positivity)
  · exact (h' R q).trans (errR_mono hR h0 (le_max_left _ _))

/-- The weight of Step 5 on the joint links. -/
@[expose] def dpsi (b : ℕ) (χ : ℝ → ℝ) (R : ℝ) (s : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLink) : ℝ :=
  psi3 (jointLinkSites b) χ R (fun r => s (.inl r)) - psi3 (jointLinkSites b) χ R fun r => s (.inr r)

theorem dpsi_eq {R : ℝ} (hR : 4 ≤ R) (g : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3) → JLab N) :
    wei b χ R (cc9 g).1 (cc9 g).2 = dpsi b χ R fun r => (g r).1 := by
  unfold wei
  rw [if_pos hR]
  have h1 : dc9 (cc9 g).1 = 1 := dc9_c9 _
  have h2 : dc9 (cc9 g).2 = 1 := dc9_c9 _
  rw [h1, h2, one_mul, one_mul]
  rfl

section
variable (hb : 0 < b) (hχ : IsCutoff χ) (hV : Vx X (jointLinkSites b) V) (hL : Vx X (jointLinkSites b) L) {G : ℝ → (Fin 2 → JLab N) → T3}
  (hG : ∀ R, 2 ≤ R → Tp X (jointLinkSites b) (G R))
include hb hχ hV hL hG

theorem dpsi_split {R : ℝ} (hR : 2 ≤ R) : Dn (jointLinkSites b) (D12 L V (G R) (dpsi b χ R)) ∧
    cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) (dpsi b χ R)) =
      cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) fun s => psi3 (jointLinkSites b) χ R fun r => s (.inl r)) +
        (-1 : ℝ) • cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) fun s => psi3 (jointLinkSites b) χ R fun r => s (.inr r)) := by
  have hR0 : 0 < R := by linarith
  have hS := stOk_joint (N := N) hb
  have h1 := slots_dn hV hL (hG R hR) (cutOk_psi3 hS.ok hχ hR0)
  have h2 := ret_dn hV hL (hG R hR) (cutOk_psi3 hS.ok hχ hR0)
  have e : ∀ z, D12 L V (G R) (dpsi b χ R) z = D12 L V (G R) (fun s => psi3 (jointLinkSites b) χ R fun r => s (.inl r)) z +
      (-1 : ℝ) • D12 L V (G R) (fun s => psi3 (jointLinkSites b) χ R fun r => s (.inr r)) z := fun z => by unfold D12 dpsi; module
  refine ⟨(h1.add (h2.const _)).congr e, ?_⟩
  rw [← h2.cs_const hS, ← h1.cs_add hS (h2.const _)]
  exact cs_congr fun z _ => e z

/-- The bound for `R < 4`. -/
theorem dpsi_small (hGb : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → Gb (jointLinkSites b) K (A * (1 + Real.log R)) (G R)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R, 2 ≤ R → R < 4 → n3 (cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) (dpsi b χ R))) ≤ B := by
  have hS := stOk_joint (N := N) hb
  obtain ⟨K, A, hA, h⟩ := hGb
  obtain ⟨c, hc, K', C, hC, hd⟩ := d12_fd hV hL K (M := 8) (by norm_num)
  obtain ⟨B, hB, hB'⟩ := fd_cs (N := N) hS.ok hS.fc hS.cell hc K' (.inl (.inl 0) : (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3))
  have hA5 : 0 ≤ A * (1 + Real.log 4) := mul_nonneg hA (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  refine ⟨2 * (C * (A * (1 + Real.log 4)) ^ 3 * B), by positivity, fun R hR hR4 => ?_⟩
  have hR0 : 0 < R := by linarith
  have hg : Gb (jointLinkSites b) K (A * (1 + Real.log 4)) (G R) := (h R hR).weak (mul_nonneg hA (by linarith [Lib.Taylor.one_le_one_add_log hR])) le_rfl
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hR0 hR4.le]) hA)
  have hk : ∀ s : Fin 3 ⊕ Fin 3 → JLink, psi3 (jointLinkSites b) χ R s ≠ 0 → ∀ a b', ∃ a' b'', enorm4 ((jointLinkSites b).pos (s (.inl a)) - (jointLinkSites b).pos (s (.inr b'))) ≤
      8 + enorm4 ((jointLinkSites b).pos (s (.inl a)) - (jointLinkSites b).pos (s (.inl a'))) +
        enorm4 ((jointLinkSites b).pos (s (.inr b')) - (jointLinkSites b).pos (s (.inr b''))) := fun s hs a b' => by
    obtain ⟨a', b'', h⟩ := psi3_cut hχ hR0 hs a b'
    exact ⟨a', b'', h.trans (by linarith)⟩
  have hl := (cutOk_psi3 (S := JLink) (dS := jointLinkSites b) hS.ok hχ hR0).le
  have h1 := hB' _ _ (by positivity) (hd (G R) _ (fun s => psi3 (jointLinkSites b) χ R fun r => s (.inl r)) hA5 hg (fun s => hl _) (cut_slots hk))
  have h2 := hB' _ _ (by positivity) (hd (G R) _ (fun s => psi3 (jointLinkSites b) χ R fun r => s (.inr r)) hA5 hg (fun s => hl _) (cut_ret hk))
  rw [(dpsi_split hb hχ hV hL hG hR).2]
  refine (n3_add_le _ _).trans ?_
  rw [n3_smul, abs_neg, abs_one, one_mul]
  linarith

end

/-- **Step 5.** -/
theorem step5 (T : TwoVertices.Stmt N) (hχ : IsCutoff χ) (h : S5 b X V L ι dR rT F) {G : ℝ → (Fin 2 → JLab N) → T3}
    (hG : ∀ R, 2 ≤ R → Tp X (jointLinkSites b) (G R))
    (hGb : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → Gb (jointLinkSites b) K (A * (1 + Real.log R)) (G R))
    (hX : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hv : ∀ R, 2 ≤ R → ∀ e e' α β, T3.mk (fun m => F R m e e' α β) = G R ![(ι e, α), (ι e', β)]) :
    ∃ C : ℝ, ∀ R, 2 ≤ R → |(cs (jCellPt b) (.inl (.inl 0)) (D12 L V (G R) (dpsi b χ R))) 2| ≤ errR C R := by
  have hS := stOk_joint (N := N) h.hb
  obtain ⟨B, hB, hs⟩ := dpsi_small h.hb hχ h.hV h.hL hG hGb
  obtain ⟨C, hC⟩ := (wei_gd T hχ h).2
  refine err_glue hB (fun R hR hR4 => (abs_le_n3 _ 2).trans (hs R hR hR4)) ⟨C, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := by linarith
  have hd := (dpsi_split h.hb hχ h.hV h.hL hG hR2).1
  have k := two_nine (b := b) (L := L) (V := V) (G := G R) (Lk := lnK b X ι dR F R) (W := dpsi b χ R) (w := wei b χ R) (fun a => ∃ e, a.1 = ι e) hX
    (fun p q ⟨e, he⟩ ⟨e', he'⟩ => by
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      obtain rfl : p1 = ι e := he
      obtain rfl : q1 = ι e' := he'
      rw [← hv R hR2 e e' p2 q2]
      refine congrArg T3.mk (funext fun m => ?_)
      exact congrFun (congrFun (lnK_val h.ret hR m e e') p2) q2)
    (fun g => dpsi_eq hR g) (fun c₁ c₂ hn => by
      unfold wei at hn
      rw [if_pos hR] at hn
      exact mul_ne_zero_iff.1 (left_ne_zero_of_mul hn)) (hd.sc hS _) 2
  rw [hd.move hS (.inl (.inl 0)) (.inr (.inl 0)), ← k]
  exact hC R hR2

end YMFlow.M3.Proofs.Ends
