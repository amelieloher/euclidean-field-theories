module

public import YMFlow.M3.Proofs.Slow.Kf

/-!
# l.slow, helper: the kernels of the joint construction at `t = 0` are `RB`

`𝒟∘` and `Q'*` have finite range, `S∘` and `𝒢∘` decay exponentially, `𝓘` has finite range and is invariant under the
coarse translations at `t = 0` (`CommMagnetic`), hence bounded.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem RB_adj_of_range {S S' : Type} {p : S → Dir → ℝ} {p' : S' → Dir → ℝ} (hp : Count p)
    {F : S → S' → LieEnd N} {C r : ℝ} (hb : ∀ s s', ‖F s s'‖ ≤ C)
    (hr : ∀ s s', r < ‖p s - p' s'‖ → F s s' = 0) : Lib.Resolvent.RB p' p (fun s' s => (F s s').transpose) :=
  RB_of_range hp (fun s' s => by rw [Matrix.norm_transpose]; exact hb s s') fun s' s h => by
    rw [hr s s' (by rwa [norm_sub_rev]), Matrix.transpose_zero]

theorem Dker0_zero (X : Lie N) (e : Link ℤ) (x : Pt ℤ) : Dker0 X 0 e x = YMFlow.Lib.Taylor.sg e x • (1 : LieEnd N) := by
  rw [YMFlow.Lib.Taylor.Dker0_eq]
  exact YMFlow.Lib.Laplace.tcM_Dm0 X e x

theorem binv_pos (K : Construction N ε) : (0 : ℝ) < (K.b : ℝ)⁻¹ :=
  inv_pos.mpr (by have := K.three_le_b; positivity)

theorem fineD_norm_le (K : Construction N ε) (X : Lie N) (e : Link ℤ) (x : Pt ℤ) :
    ‖fineD K.b X 0 e x‖ ≤ ‖(1 : LieEnd N)‖ := by
  unfold fineD
  split_ifs
  · simp
  · rw [Dker0_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (YMFlow.Lib.Laplace.abs_sg_le _ _)

theorem fineD_range (K : Construction N ε) (X : Lie N) (e : Link ℤ) (x : Pt ℤ)
    (h : (1 : ℝ) < ‖(fineLinkSites K.b).pos e - (finePtSites K.b).pos x‖) : fineD K.b X 0 e x = 0 := by
  unfold fineD
  split_ifs
  · rfl
  · rw [Dker0_zero]
    by_cases hs : e ∈ YMFlow.Lib.Misc.sL x
    swap
    · rw [YMFlow.Lib.Taylor.sg_eq_zero hs, zero_smul]
    · exfalso
      have h1 := norm_midpt_sub_end e x hs
      have h2 : ‖(fineLinkSites K.b).pos e - (finePtSites K.b).pos x‖ ≤ 1 := by
        show ‖(K.b : ℝ)⁻¹ • midpt e - (K.b : ℝ)⁻¹ • ptR x‖ ≤ 1
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_one₀ (abs_binv_le K) (norm_nonneg _) h1
      linarith

theorem fineD_RB (K : Construction N ε) (X : Lie N) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos (finePtSites K.b).pos (fineD K.b X 0) :=
  RB_of_range (count_pt (binv_pos K)) (fineD_norm_le K X) (fineD_range K X)

theorem fineD_adj_RB (K : Construction N ε) (X : Lie N) :
    Lib.Resolvent.RB (finePtSites K.b).pos (fineLinkSites K.b).pos ((fineD K.b X).adj 0) :=
  RB_adj_of_range (count_link (binv_pos K)) (fineD_norm_le K X) (fineD_range K X)

theorem count_linkSites : Count (linkSites.pos) := by
  have := count_link (r := 1) one_pos
  simp only [one_smul] at this
  exact this

theorem Q0_adj_RB (K : Construction N ε) (X : Lie N) :
    Lib.Resolvent.RB (fineLinkSites K.b).pos linkSites.pos ((QprimeKer K X).adj 0) := by
  obtain ⟨C, hC⟩ := Q0_norm_le K X
  exact RB_adj_of_range count_linkSites hC (Q0_range K X)

/-- At `t = 0`, `CommMagnetic` is the invariance under the translations. -/
theorem commMag_zero {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.CommMagnetic X dS dS') (u : Pt ℤ) (s : S) (s' : S') : F 0 (dS.shift u s) (dS'.shift u s') = F 0 s s' := by
  ext α β
  have := h u trivial 0 s s' α β
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, YMFlow.Lib.Taylor.taylorCoeff_zero_eq] at this
  simpa [magPhase, TKer.eval, Fin.sum_univ_three] using this

theorem interp_norm_le (K : Construction N ε) (X : Lie N) {I : TKer N (Link ℤ) (Link ℤ)} (hI : IsInterp K X I) :
    ∃ C : ℝ, ∀ e f, ‖I 0 e f‖ ≤ C := by
  obtain ⟨⟨r, hr⟩, hmag, -, -, -⟩ := hI
  set ρ : ℕ := ⌈(K.b : ℝ) * (r + 1)⌉₊
  refine ⟨∑ i : Dir, ∑ g ∈ ballLinks ρ, ‖I 0 g ((0 : Pt ℤ), i)‖, fun e f => ?_⟩
  have hT : I 0 e f = I 0 (e.1 - coarseZ K.b f.1, e.2) ((0 : Pt ℤ), f.2) := by
    have := commMag_zero hmag f.1 (e.1 - coarseZ K.b f.1, e.2) ((0 : Pt ℤ), f.2)
    simp only [fineLinkSites, linkSites, sub_add_cancel, zero_add, Prod.mk.eta] at this
    exact this
  rw [hT]
  set g : Link ℤ := (e.1 - coarseZ K.b f.1, e.2)
  have h0 : ∀ i g', 0 ≤ ‖I 0 g' ((0 : Pt ℤ), i)‖ := fun _ _ => norm_nonneg _
  by_cases hz : I 0 g ((0 : Pt ℤ), f.2) = 0
  · rw [hz, norm_zero]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g' _ => h0 i g'
  have hg : g ∈ ballLinks ρ := by
    have hle : enorm4 ((fineLinkSites K.b).pos g - linkSites.pos ((0 : Pt ℤ), f.2)) ≤ r :=
      not_lt.mp fun h => hz (hr 0 g _ h)
    have hb : (0 : ℝ) < K.b := by have := K.three_le_b; positivity
    simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
    intro k
    have hk := (norm_le_pi_norm _ k).trans ((YMFlow.Lib.Poly.norm_le_enorm4 _).trans hle)
    simp only [fineLinkSites, linkSites, midpt, ptR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, Pi.zero_apply, Int.cast_zero, zero_add, Real.norm_eq_abs] at hk
    have hρ : (K.b : ℝ) * (r + 1) ≤ ρ := Nat.le_ceil _
    have hs : ∀ j : Dir, (0 : ℝ) ≤ (if k = j then 1 else 0) ∧ (if k = j then (1 : ℝ) else 0) ≤ 1 := fun j => by
      split_ifs <;> norm_num
    obtain ⟨h1, h2⟩ := hs g.2
    obtain ⟨h3, h4⟩ := hs f.2
    have key : |((g.1 k : ℤ) : ℝ)| ≤ K.b * (r + 1) := by
      have e1 : ((g.1 k : ℤ) : ℝ) = K.b * ((K.b : ℝ)⁻¹ * (((g.1 k : ℤ) : ℝ) + 1 / 2 * (if k = g.2 then 1 else 0)) -
          1 / 2 * (if k = f.2 then 1 else 0)) + K.b * (1 / 2 * (if k = f.2 then 1 else 0)) -
          1 / 2 * (if k = g.2 then 1 else 0) := by field_simp; ring
      rw [e1]
      have hk' := abs_le.mp hk
      have m1 := mul_le_mul_of_nonneg_left hk'.2 hb.le
      have m2 := mul_le_mul_of_nonneg_left hk'.1 hb.le
      have m3 := mul_le_mul_of_nonneg_left h4 hb.le
      have m4 := mul_nonneg hb.le h3
      have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 ≤ K.b)
      rw [abs_le]
      constructor <;> nlinarith
    have hc := abs_le.mp (key.trans hρ)
    constructor
    · exact_mod_cast hc.1
    · exact_mod_cast hc.2
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ g' ∈ ballLinks ρ, ‖I 0 g' ((0 : Pt ℤ), i)‖)
    (fun i _ => Finset.sum_nonneg fun g' _ => h0 i g') (Finset.mem_univ f.2))
  exact Finset.single_le_sum (f := fun g' => ‖I 0 g' ((0 : Pt ℤ), f.2)‖) (fun g' _ => h0 _ g') hg

end YMFlow.M3.Proofs.Slow
