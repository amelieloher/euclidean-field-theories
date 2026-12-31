module

public import YMFlow.M3.Proofs.Ends.NineCell
public import YMFlow.M3.Proofs.Ends.LineD

/-!
# l.ends, helper: the kernels `Ξ` reproduce the affine fields (B:451-468, B:632)

A kernel from the retained links to the joint links which maps the affine fields of the retained links to those of the joint links reproduces the
constant fields and has vanishing first moments (`rep_of`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {b : ℕ}

/-- The affine fields on the joint links. -/
@[expose] def af (b : ℕ) (c : Dir → Lie N) (d : Dir → Dir → Lie N) : JLink → Lie N := affineField (jointLinkSites b).pos (jlen b) jdir c d

theorem af_le (hb : 0 < b) (c : Dir → Lie N) (d : Dir → Dir → Lie N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖af b c d s‖ ≤ B * (1 + enorm4 ((jointLinkSites b).pos s)) := by
  refine ⟨∑ i, ‖c i‖ + ∑ k, ∑ i, ‖d k i‖, by positivity, fun s => ?_⟩
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |jlen b s| ≤ 1 := by
    rcases s with e | e
    · show |(b : ℝ)⁻¹| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hb'
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
  set y := (jointLinkSites b).pos s with hy
  have y0 := enorm4_nonneg y
  have h2 : ‖c (jdir s)‖ ≤ ∑ i, ‖c i‖ := Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have h3 : ‖∑ k, y k • d k (jdir s)‖ ≤ (∑ k, ∑ i, ‖d k i‖) * enorm4 y := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul (Finset.single_le_sum (f := fun i => ‖d k i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _))
      (YMFlow.Lib.Misc.abs_le_enorm4 y k) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have c0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have d0 : 0 ≤ ∑ k, ∑ i, ‖d k i‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  show ‖jlen b s • (c (jdir s) + ∑ k, y k • d k (jdir s))‖ ≤ _
  rw [norm_smul]
  calc _ ≤ 1 * (‖c (jdir s)‖ + ‖∑ k, y k • d k (jdir s)‖) := mul_le_mul h1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by nlinarith

/-- **The kernel reproduces the affine fields.** -/
theorem rep_af (hb : 0 < b) {ι : Link ℤ → JLink} (hi : Function.Injective ι) {dR : SiteData (Link ℤ)} {L : (Fin 2 → JLab N) → T3} {A : TKer N JLink (Link ℤ)}
    (hl : LL (wS (jointLinkSites b)) (wS dR) (tl A.lab)) (hw : IsWt (wS (N := N) dR)) (h0 : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hA : ∀ i (e : FLab N), L ![i, (ι e.1, e.2)] = tl A.lab i e) (hp : ∀ e, dR.pos e = (jointLinkSites b).pos (ι e))
    {c : Dir → Lie N} {d : Dir → Dir → Lie N} (hm : A.MapsAtZero (fun e => af b c d (ι e)) (af b c d)) (i : JLab N) :
    ∑' a : JLab N, inner ℝ (lieBasis N a.2) (af b c d a.1) • z0 (L ![i, a]) = (inner ℝ (lieBasis N i.2) (af b c d i.1) : ℝ) • (1 : T3) := by
  let κ : FLab N → JLab N := fun e => (ι e.1, e.2)
  have hκ : Function.Injective κ := fun p q h => Prod.ext (hi (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  obtain ⟨B, hB, hf⟩ := af_le hb c d
  obtain ⟨m, C, hC, hg⟩ := hl.1 7
  let g : FLab N → ℝ := fun e => inner ℝ (lieBasis N e.2) (af b c d (ι e.1))
  have g1 : ∀ e : FLab N, |g e| ≤ B * wS dR e := fun e => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 e.2, one_mul]
    refine (hf _).trans (le_of_eq ?_)
    unfold wS
    rw [hp]
  have hs : Sm fun e : FLab N => g e • z0 (tl A.lab i e) := by
    refine Sm.of_le (hw.summ.mul_left (B * (C * wS (jointLinkSites b) i ^ m))) fun e => ?_
    have w1 := hw.one_le e
    have w0 : 0 < wS dR e := by linarith
    rw [n3_smul]
    refine (mul_le_mul (g1 e) (n3_z0 _) (n3_nonneg _) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = B * (n3 (tl A.lab i e) * wS dR e ^ 7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg i e) hB
  have e1 : ∑' a : JLab N, inner ℝ (lieBasis N a.2) (af b c d a.1) • z0 (L ![i, a]) = ∑' e : FLab N, g e • z0 (tl A.lab i e) := by
    refine (hκ.tsum_eq (f := fun a : JLab N => inner ℝ (lieBasis N a.2) (af b c d a.1) • z0 (L ![i, a])) fun a ha => ?_).symm.trans
      (tsum_congr fun e => ?_)
    · by_contra q
      refine ha ?_
      show _ • z0 (L ![i, a]) = 0
      rw [h0 i a fun ⟨e, he⟩ => q ⟨(e, a.2), Prod.ext he.symm rfl⟩]
      unfold z0
      rw [T3.zero_apply, zero_smul, smul_zero]
    · show _ • z0 (L ![i, (ι e.1, e.2)]) = _
      rw [hA]
  have h1 := (hs.abs 0).of_abs
  have hr : Summable fun e : FLab N => g e * A 0 i.1 e.1 i.2 e.2 := h1.congr fun e => by
    rw [T3.smul_apply, z0_apply]; rfl
  have key : ∑' e : FLab N, g e * A 0 i.1 e.1 i.2 e.2 = inner ℝ (lieBasis N i.2) (af b c d i.1) := by
    obtain ⟨m1, m2⟩ := hm i.1
    rw [← m2, hr.tsum_prod]
    unfold TKer.apply
    refine Eq.trans (tsum_congr fun e => ?_) ((innerSL ℝ (lieBasis N i.2)).map_tsum m1.of_norm).symm
    rw [tsum_fintype]
    show _ = inner ℝ (lieBasis N i.2) (matAct (A 0 i.1 e) (af b c d (ι e)))
    rw [YMFlow.Lib.Misc.inner_matAct]
    exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  refine e1.trans ?_
  refine T3.ext fun n => ?_
  rw [← hs.coef n, T3.smul_apply, ← key, ← tsum_mul_right]
  refine tsum_congr fun e => ?_
  unfold z0
  rw [T3.smul_apply, T3.smul_apply, mul_assoc]
  rfl

theorem rep_of (hb : 0 < b) {ι : Link ℤ → JLink} (hi : Function.Injective ι) {dR : SiteData (Link ℤ)} {L : (Fin 2 → JLab N) → T3} {A : TKer N JLink (Link ℤ)}
    (hl : LL (wS (jointLinkSites b)) (wS dR) (tl A.lab)) (hw : IsWt (wS (N := N) dR)) (h0 : ∀ i (a : JLab N), (¬∃ e, a.1 = ι e) → L ![i, a] = 0)
    (hA : ∀ i (e : FLab N), L ![i, (ι e.1, e.2)] = tl A.lab i e) (hp : ∀ e, dR.pos e = (jointLinkSites b).pos (ι e))
    (hm : ∀ c d, A.MapsAtZero (fun e => af b c d (ι e)) (af b c d)) : Rep b L where
  one v i := by
    have e : ∀ a : JLab N, inner ℝ (lieBasis N a.2) (af b (fun k => v (some k)) (fun _ _ => 0) a.1) = lv b v a := fun a => by
      unfold af affineField lv
      simp only [smul_zero, Finset.sum_const_zero, add_zero, inner_smul_right]
    have h := rep_af hb hi hl hw h0 hA hp (hm (fun k => v (some k)) fun _ _ => 0) i
    simp only [e] at h
    exact h
  mom v k i := by
    let P := (jointLinkSites b).pos i.1 k
    have e : ∀ a : JLab N, inner ℝ (lieBasis N a.2) (af b (fun j => P • v (some j)) (fun k' j => if k' = k then -v (some j) else 0) a.1) =
        (P - (jointLinkSites b).pos a.1 k) * lv b v a := fun a => by
      unfold af affineField lv
      rw [Finset.sum_eq_single k (fun k' _ q => by beta_reduce; rw [if_neg q, smul_zero]) fun q => absurd (Finset.mem_univ _) q]
      beta_reduce
      rw [if_pos rfl, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right]
      ring
    have h := rep_af hb hi hl hw h0 hA hp (hm (fun j => P • v (some j)) fun k' j => if k' = k then -v (some j) else 0) i
    simp only [e] at h
    refine h.trans ?_
    rw [show P - (jointLinkSites b).pos i.1 k = 0 from sub_self _, zero_mul, zero_smul]

end YMFlow.M3.Proofs.Ends
