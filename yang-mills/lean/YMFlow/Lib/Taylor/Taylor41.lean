module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor28
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.Taylor.Taylor38

/-!
# YMFlow.Lib.Taylor.Taylor41

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Lim`
- `YMFlow.M2.Proofs.CriticalField.Lin`
- `YMFlow.M2.Proofs.CriticalField.One`
- `YMFlow.M2.Proofs.CriticalField.Hyp`
- `YMFlow.M2.Proofs.CriticalField.GCl`
- `YMFlow.M2.Proofs.CriticalField.Lim2`
- `YMFlow.M2.Proofs.CriticalField.Exact2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **The Taylor equation for `A = magA1 X`**: the limit `R → ∞` of `cut_taylor` for the cutoffs `A_R`. -/
theorem lim_taylor {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (X : Lie N) (hX : ‖X‖ = 1) (e : Link ℤ) (he : ¬ inTree K.b e) (Y : Lie N)
    (n : ℕ) :
    ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
        (fun k => rB q.2 q.1 (jetI Ustar (magA1 X) k)) n +
      ∑ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) k))) n
      = 0 := by
  have hB : ∀ f, ‖magA1 X f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX
  have hBR : ∀ (R : ℕ) f, ‖cutF R (magA1 X) f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := fun R f =>
    (norm_cutF_le R _ f).trans (hB f)
  have hzero : ∀ R : ℕ, ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
        (fun k => rB q.2 q.1 (jetI Ustar (cutF R (magA1 X)) k)) n +
      ∑ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (cutF R (magA1 X) f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ),
          rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n = 0 := fun R =>
    cut_taylor hC (cutL R X hX) (ballF R) (fun f hf => cutF_support R _ f hf) e he Y n
  have hj0 : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Field ℤ (Lie N)), rB S p (jetI Ustar B 0) = 0 :=
    fun S p B => by rw [jetI_zero hC.one, rB_zero]
  refine tendsto_nhds_unique (l := (atTop : Filter ℕ)) (Tendsto.add ?_ (tendsto_finsetSum _ fun f _ => ?_))
    (tendsto_const_nhds.congr fun R => (hzero R).symm)
  · -- the W-part, by dominated convergence
    obtain ⟨Cw, hCw, hφ'⟩ := phi_bound (N := N) (c := c) (Cj := Cj) n
    have hφ := hφ' W0.toLocalTerms e Y
    choose Mk hMk0 hMk using fun k => norm_jetI_le (N := N) hD k
    obtain ⟨Mt, hMt0, hMkt⟩ : ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ k ≤ n, Mk k ≤ Mt :=
      ⟨∑ k ∈ Finset.range (n + 1), Mk k, Finset.sum_nonneg fun k _ => hMk0 k, fun k hk =>
        Finset.single_le_sum (f := Mk) (fun k _ => hMk0 k) (Finset.mem_range.2 (by omega))⟩
    have hjR : ∀ (R : ℕ) (k : ℕ), k ≤ n → ∀ l : Link ℤ,
        ‖jetI Ustar (cutF R (magA1 X)) k l‖ ≤ Mt * (1 + (pdist l.1 0 : ℝ)) ^ k := by
      intro R k hk l
      have := hMk k (B := cutF R (magA1 X)) zero_le_one (hBR R) l
      rw [one_pow, one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hMkt k hk) (by positivity))
    have hbd_s : Summable fun q : Pt ℤ × Finset (Link ℤ) => Cw * ‖Y‖ *
        ((n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n) ^ n *
          wq W0.toLocalTerms (1 + n) (4 * (1 + n) + n * n) e q :=
      (summable_wq W0.toLocalTerms _ _ e).mul_left _
    refine tendsto_tsum_of_dominated_convergence hbd_s (fun q => ?_) (Eventually.of_forall fun R q => ?_)
    · exact tendsto_polyJ (hφ q n le_rfl).1 (hj0 _ _ _)
        (fun k _ => tendsto_pi_nhds.2 fun l => jetI_tendsto hD hB k _) (fun R => hj0 _ _ _)
    · exact abs_polyJ_W_le hCw hMt0 hφ (jetI_zero hC.one _) (hjR R) q
  · -- the ρ-part: finitely many terms, eventually with the coefficient `A f`
    have hev : ∀ᶠ R : ℕ in atTop,
        polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
          (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n =
        polyJ (Ψρ K f.2 (cutF R (magA1 X) f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
          (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n := by
      filter_upwards [cutF_eventually (magA1 X) f] with R hR
      rw [hR]
    have hp0 : ∀ B : Field ℤ (Lie N),
        (((if (0 : ℕ) = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar B 0)) :
          ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) = 0 := fun B => by
      rw [hj0]; simp
    refine Tendsto.congr' hev ?_
    refine tendsto_polyJ (contDiffAt_Ψρ K f.2 _ _ n) (hp0 _) (fun k _ => ?_) (fun R => hp0 _)
    exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun l => jetI_tendsto hD hB k _)

/-- The jets `𝔞` and `𝔟` grow polynomially, uniformly in the order up to `n`. -/
theorem jets_bound {b : ℕ} (hb : 0 < b) {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} (hD : DecayHyp b Ustar)
    (X : Lie N) (hX : ‖X‖ = 1) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ n, ∀ l : Link ℤ,
      ‖jetI Ustar (magA1 X) k l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ k ∧
      ‖bJ b X k l‖ ≤ M * (1 + (pdist l.1 0 : ℝ)) ^ k := by
  choose Mk hMk0 hMk using fun k => norm_jetI_le (N := N) hD k
  refine ⟨∑ k ∈ Finset.range (n + 1), Mk k + 3,
    add_nonneg (Finset.sum_nonneg fun k _ => hMk0 k) (by norm_num), fun k hk l => ⟨?_, ?_⟩⟩
  · have h := hMk k (B := magA1 X) zero_le_one (YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX) l
    rw [one_pow, one_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := Finset.single_le_sum (f := Mk) (fun k _ => hMk0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith
  · have hS := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => hMk0 k
    unfold bJ
    split_ifs with h1
    · subst h1
      have h := norm_aT_le b hb X hX l
      have hp : (0 : ℝ) ≤ pdist l.1 0 := Nat.cast_nonneg _
      rw [pow_one]
      nlinarith
    · rw [Pi.zero_apply, norm_zero]; positivity

/-- **The linearized equation** for `d = 𝔞_n - 𝔟_n`, if `𝔞_k = 𝔟_k` for `k < n`. -/
theorem lin_eq {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (e : Link ℤ)
    (he : ¬ inTree K.b e) (Y : Lie N) {n : ℕ} (hn : 1 ≤ n)
    (hkn : ∀ k < n, jetI Ustar (magA1 X) k = bJ K.b X k) :
    ∑' q : Pt ℤ × Finset (Link ℤ), fderiv ℝ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0
        (rB q.2 q.1 (jetI Ustar (magA1 X) n - bJ K.b X n)) +
      ∑ f ∈ Fbox e (K.R₀ * K.b), fderiv ℝ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)) 0
        ((0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) n - bJ K.b X n)) = 0 := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hL := lim_taylor hC hD X hX e he Y n
  have hE := exact_polyJ K hI W0 X hX e Y hn
  obtain ⟨Cw, hCw, hφ'⟩ := phi_bound (N := N) (c := c) (Cj := Cj) n
  have hφ := hφ' W0.toLocalTerms e Y
  obtain ⟨Cw2, -, hφ2'⟩ := phi_bound (N := N) (c := c) (Cj := Cj) (n + 1)
  obtain ⟨M, hM0, hM⟩ := jets_bound hb hD X hX n
  have hsa : Summable fun q : Pt ℤ × Finset (Link ℤ) => polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
      (fun k => rB q.2 q.1 (jetI Ustar (magA1 X) k)) n :=
    Summable.of_norm_bounded ((summable_wq W0.toLocalTerms _ _ e).mul_left _) fun q => by
      rw [Real.norm_eq_abs]
      exact abs_polyJ_W_le hCw hM0 hφ (jetI_zero hC.one _) (fun k hk l => (hM k hk l).1) q
  have hsb : Summable fun q : Pt ℤ × Finset (Link ℤ) => polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
      (fun k => rB q.2 q.1 (bJ K.b X k)) n :=
    Summable.of_norm_bounded ((summable_wq W0.toLocalTerms _ _ e).mul_left _) fun q => by
      rw [Real.norm_eq_abs]
      exact abs_polyJ_W_le hCw hM0 hφ (bJ_zero _ _) (fun k hk l => (hM k hk l).2) q
  have hlinW : ∀ q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)])
      (fun k => rB q.2 q.1 (jetI Ustar (magA1 X) k)) n =
      polyJ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) (fun k => rB q.2 q.1 (bJ K.b X k)) n +
      fderiv ℝ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0
        (rB q.2 q.1 (jetI Ustar (magA1 X) n - bJ K.b X n)) := by
    intro q
    have h2 : ContDiffAt ℝ (n + 1) (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0 := by
      exact_mod_cast (hφ2' W0.toLocalTerms e Y q (n + 1) le_rfl).1
    rw [polyJ_lin hn h2 (fun k => rB q.2 q.1 (jetI Ustar (magA1 X) k)) (fun k => rB q.2 q.1 (bJ K.b X k))
      (by rw [jetI_zero hC.one, rB_zero]) (fun k hk => by rw [hkn k hk]), rB_sub]
  have hlinR : ∀ f ∈ Fbox e (K.R₀ * K.b), polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
      (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) k))) n =
      polyJ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y))
        (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k))) n +
      fderiv ℝ (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)) 0
        ((0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) n - bJ K.b X n)) := by
    intro f _
    have h2 : ContDiffAt ℝ (n + 1) (Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)) 0 := by
      exact_mod_cast contDiffAt_Ψρ K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (n + 1)
    rw [polyJ_lin hn h2
      (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) k)))
      (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (bJ K.b X k)))
      (by rw [jetI_zero hC.one, rB_zero]; simp) (fun k hk => by rw [hkn k hk]),
      Prod.mk_sub_mk, sub_self, rB_sub]
  have hsl : Summable fun q : Pt ℤ × Finset (Link ℤ) => fderiv ℝ (phiT (W0.a q.2) q.2 1 ![(rv q.2 q.1 e Y, 0)]) 0
      (rB q.2 q.1 (jetI Ustar (magA1 X) n - bJ K.b X n)) :=
    (hsa.sub hsb).congr fun q => by rw [hlinW q]; ring
  rw [tsum_congr hlinW, Finset.sum_congr rfl hlinR, hsb.tsum_add hsl, Finset.sum_add_distrib] at hL
  linarith

/-- **The jets of `log U_*` along the magnetic curve are those of `Ũ^{(t)}`**, by induction and uniqueness. -/
theorem jets_eq {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    {Cm : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hinv : IsInvExpZ (fun p p' => (critHessZ K W0 1 1 p p' : ℂ)) (fun p p' => (Cm p p' : ℂ)))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hH : ∀ p p' : FreeLinkZ K.b N, |critHessZ K W0 1 1 p p'| ≤
      C₁ * Real.exp (-(c₁ * pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1)))) (n : ℕ) :
    jetI Ustar (magA1 X) n = bJ K.b X n := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [jetI_zero hC.one, bJ_zero]
  obtain ⟨M, hM0, hM⟩ := jets_bound hb hD X hX n
  set d : Field ℤ (Lie N) := jetI Ustar (magA1 X) n - bJ K.b X n with hdd
  have h2M : 0 ≤ 2 * M := by linarith
  have hd : ∀ l : Link ℤ, ‖d l‖ ≤ 2 * M * (1 + (pdist l.1 0 : ℝ)) ^ n := fun l => by
    obtain ⟨h1, h2⟩ := hM n le_rfl l
    calc ‖d l‖ ≤ ‖jetI Ustar (magA1 X) n l‖ + ‖bJ K.b X n l‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have htree : ∀ l, inTree K.b l → d l = 0 := fun l hl => by
    simp only [hdd, Pi.sub_apply, jetI_tree hC _ n l hl, bJ_tree K hI W0 X hX n l hl, sub_zero]
  have hz : ∀ p : FreeLinkZ K.b N, ∑' p', critHessZ K W0 1 1 p p' * dcf d p'.1 = 0 := by
    rintro ⟨⟨e, α⟩, he⟩
    rw [hess_contract K W0 e he α d h2M hd htree]
    exact hess_eq_zero hC (magA1 X) e he (lieBasis N α) h2M hd
      (lin_eq hC hD hI X hX e he (lieBasis N α) hn fun k hk => ih k hk)
  have hdc : ∀ p : FreeLinkZ K.b N, |dcf d p.1| ≤ 2 * M * (1 + (pdist p.1.1.1 0 : ℝ)) ^ n :=
    fun p => (abs_dcf_le d p.1).trans (hd p.1.1)
  have h0 : ∀ p : FreeLinkZ K.b N, dcf d p.1 = 0 :=
    uniq hb (critHessZ K W0 1 1) Cm hinv hc₁ hH (fun p => dcf d p.1) hdc hz
  have hd0 : d = 0 := by
    funext l
    by_cases hl : inTree K.b l
    · exact htree l hl
    · rw [← (lieBasis N).sum_repr' (d l)]
      exact Finset.sum_eq_zero fun α _ => by
        rw [show inner ℝ (lieBasis N α) (d l) = dcf d (l, α) from rfl, h0 ⟨(l, α), hl⟩, zero_smul]
  exact sub_eq_zero.1 hd0

/-- **The first clause of `Rest`**: the insertion of `tA^{(1)}` into `log U_*`. -/
theorem clause_one {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    {Cm : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hinv : IsInvExpZ (fun p p' => (critHessZ K W0 1 1 p p' : ℂ)) (fun p p' => (Cm p p' : ℂ)))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hH : ∀ p p' : FreeLinkZ K.b N, |critHessZ K W0 1 1 p p'| ≤
      C₁ * Real.exp (-(c₁ * pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1))))
    (e : Link ℤ) (α : LieIdx N) (n : ℕ) :
    M2.taylorInsert (M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) (magA1 X) n =
      if n = 1 then inner ℝ (lieBasis N α) (magTildeA1 K.b X e) else 0 := by
  have h := congrArg (fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N α) (A e))
    (jets_eq hC hD hI X hX hinv hc₁ hH n)
  simp only [jetI] at h
  rw [YMFlow.Lib.SUChart.inner_lieBasis_sum (fun β => M2.taylorInsert (Gα Ustar e β) (magA1 X) n)] at h
  rw [show M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1 = Gα Ustar e α from rfl, h]
  unfold bJ
  split_ifs
  · rw [magTildeA1_eq]
  · simp

/-- **The first clause of `Rest`** from the bodies of x.critfield and x.critcoeff. -/
theorem rest_one {K : Construction N ε} (hI : M2.Image.Stmt N ε K) {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : M2.CritField.Body K W0 r r') (hB : M2.CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r r' Ustar Cst Lst) (e : Link ℤ) (α : LieIdx N) (n : ℕ) :
    M2.taylorInsert (M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1) (magA1 X) n =
      if n = 1 then inner ℝ (lieBasis N α) (magTildeA1 K.b X e) else 0 := by
  obtain ⟨⟨Lg, hC⟩, hD, hinv, c₁, C₁, hc₁, hH⟩ := jet_hyps hI hr hr' hexp hF hB X hX hfam
  exact clause_one hC hD hI X hX hinv hc₁ hH e α n

/-- **The last clause of `Rest`.** -/
theorem rest_G {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (hTR : M2.TaylorRules.Stmt N)
    {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : M2.CritField.Body K W0 r r') (hB : M2.CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r r' Ustar Cst Lst)
    (S S' : Finset (Link ℤ)) (G : Field ℤ (SU N) → Field ℤ (SU N) → ℝ)
    (hloc : ∀ U U' V V', (∀ e ∈ S, U e = U' e) → (∀ f ∈ S', V f = V' f) → G U V = G U' V')
    (hsm : ∀ (U V : Field ℤ (SU N)) (j : ℕ), ContDiffAt ℝ j
        (fun ab : (S → Lie N) × (S' → Lie N) =>
          G (expMul (extendZero S ab.1) U) (expMul (extendZero S' ab.2) V)) 0) (n : ℕ) :
    M2.taylorInsert (M2.coarseChart (fun V => G (Ustar V) V) 1) (magA1 X) n =
      taylorCoeff n fun t => G (magTilde K.b X t) (magField X t) := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨⟨Lg, hC⟩, hD, hinv, c₁, C₁, hc₁, hH⟩ := jet_hyps hI hr hr' hexp hF hB X hX hfam
  -- the functions
  let ι := (S × LieIdx N) ⊕ (S' × LieIdx N)
  let eq := Fintype.equivFin ι
  let Fι : ι → Field ℤ (Lie N) → ℝ := Sum.elim (fun p => Gα Ustar p.1.1 p.2) (fun p => cf p.1.1 p.2)
  let xι : ι → Pt ℤ := Sum.elim (fun p => M2.cellZ K.b p.1.1.1) (fun p => p.1.1.1)
  let F : Fin (Fintype.card ι) → Field ℤ (Lie N) → ℝ := fun i => Fι (eq.symm i)
  have hFe : ∀ x : ι, F (eq x) = Fι x := fun x => by simp [F]
  have hdec : ∀ i, M2.HasDecayCoeffs (F i) (xι (eq.symm i)) := by
    intro i
    rcases hi : eq.symm i with ⟨⟨e, he⟩, α⟩ | ⟨⟨f, hf⟩, α⟩
    · intro k
      obtain ⟨c₂, C₂, hc₂, h⟩ := hD k
      refine ⟨c₂, C₂, hc₂, ?_⟩
      simp only [F, hi, Fι, xι, Sum.elim_inl]
      exact h e α
    · simp only [F, hi, Fι, xι, Sum.elim_inr]
      exact decay_cf f α
  let aS : (Fin (Fintype.card ι) → ℝ) → (S → Lie N) := fun y e => ∑ α, y (eq (Sum.inl (e, α))) • lieBasis N α
  let bS : (Fin (Fintype.card ι) → ℝ) → (S' → Lie N) := fun y f => ∑ α, y (eq (Sum.inr (f, α))) • lieBasis N α
  let Ψ : (Fin (Fintype.card ι) → ℝ) → ℝ := fun y =>
    G (expMul (extendZero S (aS y)) 1) (expMul (extendZero S' (bS y)) 1)
  have hF0 : (fun i => F i 0) = 0 := by
    funext i
    rcases hi : eq.symm i with ⟨⟨e, he⟩, α⟩ | ⟨⟨f, hf⟩, α⟩
    · simp only [F, hi, Fι, Sum.elim_inl, Pi.zero_apply]
      rw [← taylorInsert_zero (Gα Ustar e α) 0]
      have h := clause_one hC hD hI X hX hinv hc₁ hH e α 0
      rw [show M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1 = Gα Ustar e α from rfl,
        taylorInsert_zero, if_neg (by norm_num)] at h
      rw [taylorInsert_zero]; exact h
    · simp [F, hi, Fι, cf]
  have hlin : ContDiff ℝ ⊤ (fun y : Fin (Fintype.card ι) → ℝ => (aS y, bS y)) := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_pi.2 fun e => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
    · exact contDiff_pi.2 fun f => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
  have hlin0 : (aS 0, bS 0) = (0 : (S → Lie N) × (S' → Lie N)) := by
    ext <;> simp [aS, bS]
  have hΨ : ∀ j : ℕ, ContDiffAt ℝ j Ψ fun i => F i 0 := by
    intro j
    rw [hF0]
    have h := hsm 1 1 j
    rw [← hlin0] at h
    exact ContDiffAt.comp (g := fun ab : (S → Lie N) × (S' → Lie N) =>
        G (expMul (extendZero S ab.1) 1) (expMul (extendZero S' ab.2) 1))
      (f := fun y : Fin (Fintype.card ι) → ℝ => (aS y, bS y)) 0 h
      (hlin.of_le le_top).contDiffAt
  have hgrow : GrowsPoly (magA1 X) := ⟨1, 1, YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX⟩
  obtain ⟨-, hPB⟩ := hTR.2.1 (Fintype.card ι) F (fun i => xι (eq.symm i)) hdec Ψ hΨ (magA1 X) hgrow n
  -- the left side
  obtain ⟨η, hη, hηA⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt hN hr'
  have hL : M2.taylorInsert (M2.coarseChart (fun V => G (Ustar V) V) 1) (magA1 X) n =
      M2.taylorInsert (fun B => Ψ fun i => F i B) (magA1 X) n := by
    refine taylorInsert_congr_small hη (fun B hB => ?_) _ n
    have hV : ∀ f, absSU (expMul B 1 f) ≤ r' := fun f => by
      rw [expMul_one_apply]; exact (hηA _ (hB f)).le
    simp only [M2.coarseChart, Ψ]
    refine hloc _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
    · rw [expMul_one_apply]
      simp only [extendZero, dif_pos he, aS, hFe, Fι, Sum.elim_inl, Gα, M2.coarseChart]
      rw [(lieBasis N).sum_repr', hexp _ (hC.small _ hV e)]
    · rw [expMul_one_apply, expMul_one_apply]
      simp only [extendZero, dif_pos hf, bS, hFe, Fι, Sum.elim_inr, cf]
      rw [(lieBasis N).sum_repr']
  rw [hL, hPB]
  -- the right side
  set s : ℝ → ℝ := fun t => if 1 ≤ n then t else 0 with hs
  have hpt : ∀ t : ℝ, (Ψ fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * M2.taylorInsert (F i) (magA1 X) k) =
      G (magTilde K.b X (s t)) (magField X (s t)) := by
    intro t
    simp only [Ψ]
    refine hloc _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
    · rw [expMul_one_apply, magTilde_eq, expMul_one_apply]
      simp only [extendZero, dif_pos he, aS, hFe, Fι, Sum.elim_inl]
      congr 1
      refine sum_basis_smul _ (s t) (aT K.b X e) fun α => ?_
      have h := clause_one hC hD hI X hX hinv hc₁ hH e α
      simp only [show M2.coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1 = Gα Ustar e α
        from rfl] at h
      simp only [h, sum_pow_ite, magTildeA1_eq, hs]
    · rw [expMul_one_apply, magField_eq_expMul]
      simp only [extendZero, dif_pos hf, bS, hFe, Fι, Sum.elim_inr]
      congr 1
      refine sum_basis_smul _ (s t) (magA1 X f) fun α => ?_
      simp only [taylorInsert_cf, sum_pow_ite, hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [taylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [hpt 0]
    simp [hs]
  · have hst : ∀ t, s t = t := fun t => by simp [hs, show 1 ≤ n from hn]
    congr 1
    funext t
    rw [hpt t, hst t]

/-- **The insertion into the second derivative at `U_*`.** -/
theorem lim2 {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (X : Lie N) (hX : ‖X‖ = 1) (e e' : Link ℤ) (Y Y' : Lie N) {x : Pt ℤ}
    (hHB : ∀ k, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CoeffBound (Hfun K W0 Ustar e e' Y Y') 0 ![x] k c₁ C₁) (n : ℕ) :
    M2.taylorInsert (Hfun K W0 Ustar e e' Y Y') (magA1 X) n =
      ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y'))
          (fun k => rB q.2 q.1 (jetI Ustar (magA1 X) k)) n +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
          polyJ (Ψρ2 K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
            (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (magA1 X) k))) n := by
  have hB : ∀ f, ‖magA1 X f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX
  have hBR : ∀ (R : ℕ) f, ‖cutF R (magA1 X) f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := fun R f =>
    (norm_cutF_le R _ f).trans (hB f)
  obtain ⟨c₁, C₁, hc₁, hHn⟩ := hHB n
  have hL : Tendsto (fun R : ℕ => M2.taylorInsert (Hfun K W0 Ustar e e' Y Y') (cutF R (magA1 X)) n) atTop
      (𝓝 (M2.taylorInsert (Hfun K W0 Ustar e e' Y Y') (magA1 X) n)) := tendsto_insert_cut hc₁ hHn hB
  have hcut : ∀ R : ℕ, M2.taylorInsert (Hfun K W0 Ustar e e' Y Y') (cutF R (magA1 X)) n =
      ∑' q : Pt ℤ × Finset (Link ℤ), polyJ (phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y'))
          (fun k => rB q.2 q.1 (jetI Ustar (cutF R (magA1 X)) k)) n +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b),
          polyJ (Ψρ2 K f.2 (cutF R (magA1 X) f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
            (fun k => ((if k = 1 then 1 else 0 : ℝ),
              rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n := by
    intro R
    have h1 := taylorCoeff_line (Hfun K W0 Ustar e e' Y Y') 0 (cutF R (magA1 X)) (ballF R)
      (fun f hf => cutF_support R _ f hf) n hHn.1
    have h2 := cut_taylor2 hC (cutL R X hX) (ballF R) (fun f hf => cutF_support R _ f hf) e e' Y Y' n
    have h3 : hessCurve K W0 Ustar (cutL R X hX) e e' Y Y' =
        fun s => Hfun K W0 Ustar e e' Y Y' (0 + s • cutF R (magA1 X)) :=
      funext fun s => hessCurve_eq K W0 Ustar R X hX e e' Y Y' s
    rw [h3, h1] at h2
    exact h2
  have hj0 : ∀ (S : Finset (Link ℤ)) (p : Pt ℤ) (B : Field ℤ (Lie N)), rB S p (jetI Ustar B 0) = 0 :=
    fun S p B => by rw [jetI_zero hC.one, rB_zero]
  refine tendsto_nhds_unique (l := (atTop : Filter ℕ)) hL ?_
  refine (Tendsto.add ?_ (tendsto_finsetSum _ fun f _ => ?_)).congr fun R => (hcut R).symm
  · obtain ⟨Cw, hCw, hφ'⟩ := phi2_bound (N := N) (c := c) (Cj := Cj) n
    have hφ := hφ' W0.toLocalTerms e e' Y Y'
    choose Mk hMk0 hMk using fun k => norm_jetI_le (N := N) hD k
    obtain ⟨Mt, hMt0, hMkt⟩ : ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ k ≤ n, Mk k ≤ Mt :=
      ⟨∑ k ∈ Finset.range (n + 1), Mk k, Finset.sum_nonneg fun k _ => hMk0 k, fun k hk =>
        Finset.single_le_sum (f := Mk) (fun k _ => hMk0 k) (Finset.mem_range.2 (by omega))⟩
    have hjR : ∀ (R : ℕ) (k : ℕ), k ≤ n → ∀ l : Link ℤ,
        ‖jetI Ustar (cutF R (magA1 X)) k l‖ ≤ Mt * (1 + (pdist l.1 0 : ℝ)) ^ k := by
      intro R k hk l
      have := hMk k (B := cutF R (magA1 X)) zero_le_one (hBR R) l
      rw [one_pow, one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hMkt k hk) (by positivity))
    have hbd_s : Summable fun q : Pt ℤ × Finset (Link ℤ) => Cw * (‖Y‖ * ‖Y'‖) *
        ((n.factorial : ℝ) * (1 + Mt) * (1 + (pdist e.1 0 : ℝ)) ^ n) ^ n *
          wq W0.toLocalTerms (2 + n) (4 * (2 + n) + n * n) e q :=
      (summable_wq W0.toLocalTerms _ _ e).mul_left _
    refine tendsto_tsum_of_dominated_convergence hbd_s (fun q => ?_) (Eventually.of_forall fun R q => ?_)
    · exact tendsto_polyJ (hφ q n le_rfl).1 (hj0 _ _ _)
        (fun k _ => tendsto_pi_nhds.2 fun l => jetI_tendsto hD hB k _) (fun R => hj0 _ _ _)
    · exact abs_polyJ_gen (mul_nonneg hCw (by positivity)) hMt0
        (fun q => phiT (W0.a q.2) q.2 1 (β2 q.2 q.1 e e' Y Y')) hφ (jetI_zero hC.one _) (hjR R) q
  · have hev : ∀ᶠ R : ℕ in atTop,
        polyJ (Ψρ2 K f.2 (magA1 X f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
          (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n =
        polyJ (Ψρ2 K f.2 (cutF R (magA1 X) f) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y) (rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'))
          (fun k => ((if k = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar (cutF R (magA1 X)) k))) n := by
      filter_upwards [cutF_eventually (magA1 X) f] with R hR
      rw [hR]
    have hp0 : ∀ B : Field ℤ (Lie N),
        (((if (0 : ℕ) = 1 then 1 else 0 : ℝ), rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (jetI Ustar B 0)) :
          ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) = 0 := fun B => by
      rw [hj0]; simp
    refine Tendsto.congr' hev ?_
    refine tendsto_polyJ (contDiffAt_Ψρ2 K f.2 _ _ _ n) (hp0 _) (fun k _ => ?_) (fun R => hp0 _)
    exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun l => jetI_tendsto hD hB k _)

/-- **The insertion into the second derivative at `U_*`** is `[tⁿ]` along `(U^{(t)}, Ũ^{(t)})`. -/
theorem insert_hess {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Lg : Linf N → Linf N} (hC : CutHyp K W0 r r' Ustar Lg)
    (hD : DecayHyp K.b Ustar) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1)
    {Cm : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hinv : IsInvExpZ (fun p p' => (critHessZ K W0 1 1 p p' : ℂ)) (fun p p' => (Cm p p' : ℂ)))
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hH : ∀ p p' : FreeLinkZ K.b N, |critHessZ K W0 1 1 p p'| ≤
      C₁ * Real.exp (-(c₁ * pdist (M2.cellZ K.b p.1.1.1) (M2.cellZ K.b p'.1.1.1))))
    (e e' : Link ℤ) (Y Y' : Lie N) {x : Pt ℤ}
    (hHB : ∀ k, ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ M2.CoeffBound (Hfun K W0 Ustar e e' Y Y') 0 ![x] k c₂ C₂) (n : ℕ) :
    M2.taylorInsert (Hfun K W0 Ustar e e' Y Y') (magA1 X) n =
      taylorCoeff n (fun t => actionHess W0.toLocalTerms (magTilde K.b X t) e e' Y Y') +
        ∑ f ∈ Fbox e (K.R₀ * K.b) ∪ Fbox e' (K.R₀ * K.b), taylorCoeff n (fun t =>
          hterm (gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y') := by
  rw [lim2 hC hD X hX e e' Y Y' hHB n]
  have hj : ∀ k, jetI Ustar (magA1 X) k = bJ K.b X k := fun k => jets_eq hC hD hI X hX hinv hc₁ hH k
  simp only [hj]
  congr 1
  · rw [← exact_W2 K X hX W0 e e' Y Y' n]
    refine tsum_congr fun q => ?_
    rw [polyJ_line']
    congr 1
    funext k
    rw [rB_bJ]
  · exact Finset.sum_congr rfl fun f _ => exact_rho2 K X e e' Y Y' f n

end YMFlow.Lib.Taylor
