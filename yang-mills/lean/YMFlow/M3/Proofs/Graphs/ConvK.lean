module

public import YMFlow.M3.Proofs.Graphs.Conv

/-!
# x.graphs, stage 3j: the two gauges are gauge conditions
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped Classical ContDiff ENNReal

variable {N : ℕ}

/-- The approximation of a coordinate derivative of a resolvent entry by that of the partial sum of the series. -/
theorem walk_split {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [CompleteSpace V] {R : Type}
    [CommRing R] [CoordAbs R] [DecidableEq R] (W : WalkW R) (ρ : Rep N V) (U : Field R (SU N)) {S : ℕ → ℝ} {y : Pt R}
    {ξ : AF R N → XF R V} (hξ : Src S y ξ) (u : V →L[ℝ] ℝ) {K : ℝ} (hu : ‖u‖ ≤ K) (x : Pt R)
    {ξF : Field R (Lie N) → Pt R → V} (hF : ∀ (A : AF R N) z, ξ A z = ξF (fun e => A e) z) {F : Field R (Lie N) → ℝ}
    (hFF : ∀ A : AF R N, F (fun e => A e) = u (RA W ρ U A (ξ A) x)) {l : ℕ} (es : Fin l → Link R) (v : Fin l → Lie N)
    (n : ℕ) :
    |dirDeriv F 0 es v -
        dirDeriv (fun B => ∑ k ∈ Finset.range n, u ((stepF W ρ (expMul B U))^[k] (ξF B) x)) 0 es v| ≤
      walkM W.q (W.a ρ) K S l * ((1 + (n : ℝ)) ^ l * W.q ^ n) * ∏ r, ‖v r‖ := by
  have hcT := contDiff_TA W ρ U
  have hcR := contDiff_RA W ρ U
  have hcg : ContDiff ℝ ω fun A => evX u x (∑ k ∈ Finset.range n, (TA W ρ U A ^ k) (ξ A)) :=
    (evX u x).contDiff.comp (ContDiff.sum fun k _ => (hcT.pow k).clm_apply hξ.smooth)
  have hct : ContDiff ℝ ω fun A => evX u x ((TA W ρ U A ^ n * RA W ρ U A) (ξ A)) :=
    (evX u x).contDiff.comp (((hcT.pow n).mul hcR).clm_apply hξ.smooth)
  have hc : ContDiff ℝ ω fun A => u (RA W ρ U A (ξ A) x) :=
    (evX u x).contDiff.comp (hcR.clm_apply hξ.smooth)
  have hg : ∀ A : AF R N, evX u x (∑ k ∈ Finset.range n, (TA W ρ U A ^ k) (ξ A)) =
      ∑ k ∈ Finset.range n, u ((stepF W ρ (expMul (fun e => A e) U))^[k] (ξF fun e => A e) x) := by
    intro A
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evX_apply, TA_pow_apply, show (fun z => ξ A z) = ξF fun e => A e from funext (hF A)]
  have hs : (fun A => u (RA W ρ U A (ξ A) x)) = (fun A => evX u x (∑ k ∈ Finset.range n, (TA W ρ U A ^ k) (ξ A))) +
      fun A => evX u x ((TA W ρ U A ^ n * RA W ρ U A) (ξ A)) := by
    funext A
    rw [Pi.add_apply, ← map_add]
    change evX u x (RA W ρ U A (ξ A)) = _
    congr 1
    conv_lhs => rw [RA_eq_sum W ρ U A n]
    rw [_root_.add_apply, _root_.sum_apply]
  rw [dirDeriv_eq_iter hc (fun A => (hFF A).symm) es v, dirDeriv_eq_iter hcg hg es v, hs,
    iteratedFDeriv_add_apply (hcg.of_le le_top).contDiffAt (hct.of_le le_top).contDiffAt, _root_.add_apply,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [norm_sgl]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [← mul_assoc]
  exact walk_tail W ρ U hξ u hu x n l

theorem tendsto_rate {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (l : ℕ) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)) ^ l * q ^ n) atTop (𝓝 0) := by
  have hk : 0 < -Real.log q / 2 := by have := Real.log_neg hq hq1; linarith
  refine squeeze_zero (fun n => by positivity) (fun n => absC_spec hq hq1 l (n + 1)) ?_
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(-Real.log q / 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hk)
  simpa using h0.const_mul (absC q l)

variable (Q : ConvD N) {l : ℕ} (es : Fin l → Link ℤ) (v : Fin l → Lie N)

theorem ConvD.conv_walk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [CompleteSpace V]
    {W : WalkW ℤ} {Ws : (m : ℕ) → WalkW (Torus (Q.Ls m))} (hW : Compat Q W Ws) (ρ : Rep N V) {S : ℕ → ℝ} {y : Pt ℤ}
    {ys : (m : ℕ) → Pt (Torus (Q.Ls m))} {ξ : AF ℤ N → XF ℤ V} {ξs : (m : ℕ) → AF (Torus (Q.Ls m)) N → XF (Torus (Q.Ls m)) V}
    (hξ : Src S y ξ) (hξs : ∀ m, Src S (ys m) (ξs m)) (u : V →L[ℝ] ℝ) (x : Pt ℤ)
    {ξF : Field ℤ (Lie N) → Pt ℤ → V} {ξFs : (m : ℕ) → Field (Torus (Q.Ls m)) (Lie N) → Pt (Torus (Q.Ls m)) → V}
    (hF : ∀ (A : AF ℤ N) z, ξ A z = ξF (fun e => A e) z) (hFs : ∀ m (A : AF (Torus (Q.Ls m)) N) z, ξs m A z = ξFs m (fun e => A e) z)
    (hJ : ∀ z, JC (fun m t => ξFs m (fldT (fun i => projLink (Q.Ls m) (es i)) v t) (proj (Q.Ls m) z))
      fun t => ξF (fldT es v t) z)
    {F : Field ℤ (Lie N) → ℝ} {Fs : (m : ℕ) → Field (Torus (Q.Ls m)) (Lie N) → ℝ}
    (hFF : ∀ A : AF ℤ N, F (fun e => A e) = u (RA W ρ Q.U A (ξ A) x))
    (hFFs : ∀ m (A : AF (Torus (Q.Ls m)) N), Fs m (fun e => A e) = u (RA (Ws m) ρ (Q.Us m) A (ξs m A) (proj (Q.Ls m) x))) :
    Tendsto (fun m => dirDeriv (Fs m) 0 (fun r => projLink (Q.Ls m) (es r)) v) atTop (𝓝 (dirDeriv F 0 es v)) := by
  have hρ : Tendsto (fun n : ℕ => walkM W.q (W.a ρ) ‖u‖ S l * ((1 + (n : ℝ)) ^ l * W.q ^ n) * ∏ r, ‖v r‖) atTop (𝓝 0) := by
    simpa using ((tendsto_rate W.hq0 W.hq1 l).const_mul (walkM W.q (W.a ρ) ‖u‖ S l)).mul_const (∏ r, ‖v r‖)
  have hc : ∀ (m n : ℕ), walkM (Ws m).q ((Ws m).a ρ) ‖u‖ S l * ((1 + (n : ℝ)) ^ l * (Ws m).q ^ n) * ∏ r, ‖v r‖ =
      walkM W.q (W.a ρ) ‖u‖ S l * ((1 + (n : ℝ)) ^ l * W.q ^ n) * ∏ r, ‖v r‖ := by
    intro m n
    have ha : (Ws m).a ρ = W.a ρ := by unfold WalkW.a; rw [hW.hq]
    rw [ha, hW.hq]
  have h1 := fun n m => (walk_split (Ws m) ρ (Q.Us m) (hξs m) u le_rfl (proj (Q.Ls m) x) (hFs m) (hFFs m)
      (fun r => projLink (Q.Ls m) (es r)) v n).trans (hc m n).le
  have h2 := fun n => walk_split W ρ Q.U hξ u le_rfl x hF hFF es v n
  have h3 : ∀ n, Tendsto (fun m => dirDeriv (fun B => ∑ k ∈ Finset.range n,
      u ((stepF (Ws m) ρ (expMul B (Q.Us m)))^[k] (ξFs m B) (proj (Q.Ls m) x))) 0 (fun r => projLink (Q.Ls m) (es r)) v) atTop
      (𝓝 (dirDeriv (fun B => ∑ k ∈ Finset.range n, u ((stepF W ρ (expMul B Q.U))^[k] (ξF B) x)) 0 es v)) := by
    intro n
    have h : JC (fun m t => ∑ k ∈ Finset.range n, u ((stepF (Ws m) ρ (expMul (fldT (fun i => projLink (Q.Ls m) (es i)) v t)
        (Q.Us m)))^[k] (ξFs m (fldT (fun i => projLink (Q.Ls m) (es i)) v t)) (proj (Q.Ls m) x)))
        fun t => ∑ k ∈ Finset.range n, u ((stepF W ρ (expMul (fldT es v t) Q.U))^[k] (ξF (fldT es v t)) x) :=
      JC.sum _ fun k => (Q.jc_iter es v hW ρ k hJ x).clm u
    exact h.tendsto l _
  exact tendsto_of_split hρ h1 h2 h3

/-! ## Indicators -/

theorem tendsto_ind {P : ℕ → Prop} [∀ m, Decidable (P m)] {p : Prop} [Decidable p] (h : ∀ᶠ m in atTop, P m ↔ p) :
    Tendsto (fun m => if P m then (1 : ℝ) else 0) atTop (𝓝 (if p then 1 else 0)) :=
  tendsto_const_nhds.congr' (h.mono fun m hm => by simp only [hm])

theorem ConvD.conv_D (i : Link ℤ × LieIdx N) (φ : Pt ℤ × LieIdx N) :
    Tendsto (fun m => dirDeriv (fun A => gaugeDKer (expMul A (Q.Us m)) 0 (projLink (Q.Ls m) i.1, i.2)
      (proj (Q.Ls m) φ.1, φ.2)) 0 (fun r => projLink (Q.Ls m) (es r)) v) atTop
      (𝓝 (dirDeriv (fun A => gaugeDKer (expMul A Q.U) 0 i φ) 0 es v)) := by
  obtain ⟨e, γ⟩ := i
  obtain ⟨y, β⟩ := φ
  have h1 := JC.bilin (ContinuousLinearMap.mul ℝ ℝ)
    (JC.const (V := Fin l → ℝ) (tendsto_ind (YMFlow.Lib.Critical.proj_eq_ev Q.hL e.tgt y)))
    ((Q.jc_Ad es v (repC N) e).clm (entL γ (bs β)))
  have h2 := JC.const (V := Fin l → ℝ) (tendsto_ind ((YMFlow.Lib.Critical.proj_eq_ev Q.hL e.1 y).mono fun m hm =>
    and_congr hm (Iff.refl (γ = β)))).neg
  have h3 := (h1.add h2).tendsto l fun i => Pi.single i 1
  convert h3 using 2
  · unfold dirDeriv
    congr 2
    funext t
    change gaugeDKer (expMul (fldT (fun i => projLink (Q.Ls _) (es i)) v t) (Q.Us _)) 0 (projLink (Q.Ls _) e, γ)
      (proj (Q.Ls _) y, β) = _
    rw [gaugeDKer_zero, Lib.Misc.projLink_tgt, sub_eq_add_neg, ContinuousLinearMap.mul_apply', ite_mul, one_mul, zero_mul]
    simp only [← repC_bs]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs <;> rfl
    · first | rfl | congr
  · unfold dirDeriv
    congr 2
    funext t
    change gaugeDKer (expMul (fldT es v t) Q.U) 0 (e, γ) (y, β) = _
    rw [gaugeDKer_zero, sub_eq_add_neg, ContinuousLinearMap.mul_apply', ite_mul, one_mul, zero_mul]
    simp only [← repC_bs]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs <;> rfl
    · first | rfl | congr

end YMFlow.M3.Proofs.Graphs
