module

public import YMFlow.M3.Proofs.Ends.EndG
public import YMFlow.Lib.Ward.PH1

/-!
# l.ends, helper: the retained lines as dressed kernels

`app_ker`: `Ξ𝒢Ξ*` is the kernel `𝒢` on the retained links with `Ξ` applied in both slots. `fund_aff`: `𝒢_R = 𝒢_2 + log(R/2)(log 2)⁻¹(𝒢_4 - 𝒢_2)`, so the
kernels of l.kernels grow at most linearly in `log R`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- **The dressed kernel.** -/
theorem app_ker {ι : Link ℤ → JLink} (hi : Function.Injective ι) {L Gr : (Fin 2 → JLab N) → T3} {F : TKer N JLink (Link ℤ)} {Gk : TKer N (Link ℤ) (Link ℤ)}
    (hL : ∀ (i : JLab N) (e : FLab N), L ![i, (ι e.1, e.2)] = tl F.lab i e) (h0 : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hG : ∀ z : Fin 2 → FLab N, Gr (lz ι z) = tl Gk.lab (z 0) (z 1)) (hs : ∀ x : Fin 2 → JLab N, Sm fun a : Fin 2 → JLab N => (∏ r, L ![x r, a r]) * Gr a)
    (n1 : NN Gk F.adj) (n2 : NN F (Gk.mul F.adj)) (x : Fin 2 → JLab N) :
    app (fun _ => L) Gr x = tl (F.mul (Gk.mul F.adj)).lab (x 0) (x 1) := by
  let f : FLab N × FLab N → T3 := fun p => tl F.lab (x 0) p.1 * (tl Gk.lab p.1 p.2 * tl F.lab (x 1) p.2)
  let e : FLab N × FLab N → Fin 2 → JLab N := fun p => lz ι ![p.1, p.2]
  have he : Function.Injective e := fun p q h => by
    have := lz_inj hi h
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  have hf : ∀ p, (∏ r, L ![x r, e p r]) * Gr (e p) = f p := fun p => by
    rw [Fin.prod_univ_two, hG]
    show L ![x 0, (ι p.1.1, p.1.2)] * L ![x 1, (ι p.2.1, p.2.2)] * tl Gk.lab p.1 p.2 = _
    rw [hL, hL]
    show _ = tl F.lab (x 0) p.1 * (tl Gk.lab p.1 p.2 * tl F.lab (x 1) p.2)
    ring
  have sf : Sm f := ((hs x).comp_inj he).congr fun p => congrArg n3 (hf p)
  have h1 : app (fun _ => L) Gr x = ∑' p, f p := by
    unfold app
    rw [← he.tsum_eq (f := fun a : Fin 2 → JLab N => (∏ r, L ![x r, a r]) * Gr a) fun a ha => ?_]
    · exact tsum_congr hf
    · have hp := left_ne_zero_of_mul ha
      rw [Fin.prod_univ_two] at hp
      have k0 : ∃ e, (a 0).1 = ι e := by by_contra q; exact left_ne_zero_of_mul hp (h0 _ _ q)
      have k1 : ∃ e, (a 1).1 = ι e := by by_contra q; exact right_ne_zero_of_mul hp (h0 _ _ q)
      obtain ⟨e0, k0⟩ := k0
      obtain ⟨e1, k1⟩ := k1
      refine ⟨((e0, (a 0).2), (e1, (a 1).2)), funext fun r => ?_⟩
      fin_cases r
      exacts [Prod.ext k0.symm rfl, Prod.ext k1.symm rfl]
  rw [h1, sf.tsum_prod, n2.mul_lab, n1.mul_lab]
  unfold mm
  refine tsum_congr fun p => ?_
  have hm : Sm fun q : FLab N => tl Gk.lab p q * tl F.adj.lab q (x 1) := Sm.of_le (n1 p (x 1)) fun q => n3_mul_le _ _
  show ∑' q, tl F.lab (x 0) p * (tl Gk.lab p q * tl F.lab (x 1) q) = _
  exact hm.summable.tsum_mul_left (tl F.lab (x 0) p)

/-! ## The kernels in `log R` -/

theorem fund_aff {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (h : IsFundSol W0 X G S) {R : ℝ} (hR : 2 ≤ R) (p q : FLab N) :
    tl (G R).lab p q = tl (G 2).lab p q + (Real.log (R / 2) * (Real.log 2)⁻¹) • (tl (G 4).lab p q - tl (G 2).lab p q) := by
  have h1 := mk_aff X linkSites linkSites G (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e'))
    (fun _ _ _ _ => (contDiff_gdot _ _ _ _ _ _).contDiffAt) (fun R hR j s s' α β => (h.2.2 R hR j).1 s s' α β) hR p.1 q.1 p.2 q.2
  have h2 := gdot_aff h p.1 q.1 p.2 q.2
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e1 : tl (G R).lab p q = tl (G 2).lab p q + Real.log (R / 2) • T3.mk (fun n => GdotKer X n p.1 q.1 p.2 q.2) := h1
  have e2 : tl (G 4).lab p q = tl (G 2).lab p q + Real.log 2 • T3.mk (fun n => GdotKer X n p.1 q.1 p.2 q.2) := h2
  rw [e1, e2, add_sub_cancel_left, smul_smul, mul_assoc, inv_mul_cancel₀ l2, mul_one]

/-- **The kernels of l.kernels grow at most linearly in `log R`.** -/
theorem fund_gg {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
    (h : IsFundSol W0 X G S) : ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 2 ≤ R → ∀ p q : FLab N,
      n3 (tl (G R).lab p q) ≤ A * (1 + Real.log R) * (wS linkSites p * wS linkSites q) ^ K := by
  obtain ⟨K₂, C₂, h2, g2⟩ := gg_of_poly (h.1 2 le_rfl).2.2.2.2.1
  obtain ⟨K₄, C₄, h4, g4⟩ := gg_of_poly (h.1 4 (by norm_num)).2.2.2.2.1
  refine ⟨max K₂ K₄, 3 * C₂ + 2 * C₄, by positivity, fun R hR p q => ?_⟩
  set w := wS linkSites p * wS linkSites q with hw
  have w1 : 1 ≤ w := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (YMFlow.Lib.Misc.enorm4_nonneg _)) (le_add_of_nonneg_right (YMFlow.Lib.Misc.enorm4_nonneg _))
  have a2 : n3 (tl (G 2).lab p q) ≤ C₂ * w ^ max K₂ K₄ := by
    refine (g2 p q).trans (mul_le_mul_of_nonneg_left ?_ h2)
    rw [← mul_pow]; exact pow_le_pow_right₀ w1 (le_max_left _ _)
  have a4 : n3 (tl (G 4).lab p q) ≤ C₄ * w ^ max K₂ K₄ := by
    refine (g4 p q).trans (mul_le_mul_of_nonneg_left ?_ h4)
    rw [← mul_pow]; exact pow_le_pow_right₀ w1 (le_max_right _ _)
  have l0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have l2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have lc : |Real.log (R / 2) * (Real.log 2)⁻¹| ≤ 2 * Real.log R := by
    have e1 : Real.log (R / 2) = Real.log R - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have e2 : 0 ≤ Real.log (R / 2) := Real.log_nonneg (by linarith)
    have e3 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [abs_of_nonneg (mul_nonneg e2 (by positivity))]
    calc _ ≤ Real.log R * 2 := mul_le_mul (by linarith) e3 (by positivity) l0
      _ = _ := mul_comm _ _
  have hs := n3_sub_le (tl (G 4).lab p q) (tl (G 2).lab p q)
  rw [fund_aff h hR]
  refine (n3_add_le _ _).trans ?_
  rw [n3_smul]
  have m0 : 0 ≤ w ^ max K₂ K₄ := by positivity
  have m1 := mul_le_mul lc (hs.trans (add_le_add a4 a2)) (n3_nonneg _) (by positivity)
  have m2 : 0 ≤ C₂ * w ^ max K₂ K₄ := mul_nonneg h2 m0
  have m4 : 0 ≤ C₄ * w ^ max K₂ K₄ := mul_nonneg h4 m0
  nlinarith [mul_nonneg m2 l0, mul_nonneg m4 l0]

/-- A function on the retained labels, from a bound on one lattice. -/
theorem gb_ret {ι : Link ℤ → JLink} {Gr : (Fin 2 → JLab N) → T3} {g : FLab N → FLab N → T3} (hG : ∀ z : Fin 2 → FLab N, Gr (lz ι z) = g (z 0) (z 1))
    (h0 : ∀ x, Gr x ≠ 0 → ∃ z, lz ι z = x) {B A : ℝ} {M : ℕ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hw : ∀ e : Link ℤ, 1 + enorm4 (midpt e) ≤ B * (1 + enorm4 ((jointLinkSites b).pos (ι e))))
    (hg : ∀ p q, n3 (g p q) ≤ A * (wS linkSites p * wS linkSites q) ^ M) : Gb (jointLinkSites b) M (A * (B * B) ^ M) Gr := fun x => by
  by_cases q : Gr x = 0
  · rw [q, n3_zero]
    have := one_le_wg (dS := jointLinkSites b) x
    positivity
  · obtain ⟨z, rfl⟩ := h0 x q
    rw [hG]
    refine (hg _ _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ M) hA
    · exact mul_nonneg (add_nonneg zero_le_one (YMFlow.Lib.Misc.enorm4_nonneg _)) (add_nonneg zero_le_one (YMFlow.Lib.Misc.enorm4_nonneg _))
    · unfold wg
      rw [Fin.prod_univ_two]
      refine (mul_le_mul (hw (z 0).1) (hw (z 1).1) (add_nonneg zero_le_one (YMFlow.Lib.Misc.enorm4_nonneg _))
        (mul_nonneg hB (add_nonneg zero_le_one (YMFlow.Lib.Misc.enorm4_nonneg _)))).trans (le_of_eq ?_)
      show _ = B * B * ((1 + enorm4 ((jointLinkSites b).pos (ι (z 0).1))) * (1 + enorm4 ((jointLinkSites b).pos (ι (z 1).1))))
      ring

end YMFlow.M3.Proofs.Ends
