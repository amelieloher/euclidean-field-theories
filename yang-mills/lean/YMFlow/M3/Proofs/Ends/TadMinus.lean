module

public import YMFlow.M3.Proofs.Ends.Verts
public import YMFlow.M3.Proofs.Ends.GapEnd
public import YMFlow.M3.Proofs.Ends.EnergyFine
public import YMFlow.Lib.Ward.RAA1

/-!
# l.ends, helper: the tadpole of the joint space at `ϑ = 0` on the fine labels (B:605)

At `ϑ = 0` the tadpole vanishes on the coarse labels (by the inversion), so on a fine label it is its retained component, the sum against
the column of `Ξ_f`. That sum is the tadpole of the fine lattice for the fine families: the cubic vertices against the columns of `Ξ_f` are
those of the fine lattice (`ret_three`), the gapped line meets the cubic vertex only at two coarse labels of one link, where it vanishes
(`cp_ggx`), the first derivative of the Haar density of the coarse field vanishes, and the ghosts live on the fine field.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Taylor (dD atI extK)

variable {N : ℕ}

/-! ## Generalities -/

section Generic

variable {F Gp C CG : Type} (S : LoopSpace F Gp C CG) (G : Fin 3 → F → F → ℝ) (Nk : Fin 3 → Gp → F → ℝ)

/-- **The tadpole in `ℝ[t]/(t³)`**, for absolutely convergent sums. -/
theorem tad_T3 (i : F) (h1 : Sm fun p : F × F => tl G p.1 p.2 * T3.mk (S.phiV 3 ![i, p.2, p.1]))
    (h2 : Sm fun p : Gp × F => tl Nk p.1 p.2 * T3.mk (S.dV 1 ![i] p.2 p.1)) :
    T3.mk (fun n => S.tadpole G Nk i n) = T3.mk (S.wV 1 ![i]) +
      (1 / 2 : ℝ) • ∑' p : F × F, tl G p.1 p.2 * T3.mk (S.phiV 3 ![i, p.2, p.1]) -
      ∑' p : Gp × F, tl Nk p.1 p.2 * T3.mk (S.dV 1 ![i] p.2 p.1) := by
  refine T3.ext fun n => ?_
  have a1 := tsum_of_sm (n := n) h1 fun p => T3.coefProd_two (fun m => G m p.1 p.2) (S.phiV 3 ![i, p.2, p.1]) n
  have a2 := tsum_of_sm (n := n) h2 fun p => T3.coefProd_two (fun m => Nk m p.1 p.2) (S.dV 1 ![i] p.2 p.1) n
  show S.wV 1 ![i] n + 1 / 2 * _ - _ = _
  rw [a1, a2]
  rfl

/-- The two sums of the tadpole converge absolutely, from `LoopSpace.AbsConv`. -/
theorem tad_sm {ψ : (Dir → ℝ) → ℝ} (h : S.AbsConv G Nk ψ) (i : F) :
    (Sm fun p : F × F => tl G p.1 p.2 * T3.mk (S.phiV 3 ![i, p.2, p.1])) ∧
      Sm fun p : Gp × F => tl Nk p.1 p.2 * T3.mk (S.dV 1 ![i] p.2 p.1) :=
  ⟨Sm.of_abs fun n => ((h.2 n).1 i).1.congr fun p => by
      rw [T3.coefProd_two]; rfl,
    Sm.of_abs fun n => ((h.2 n).1 i).2.congr fun p => by
      rw [T3.coefProd_two]; rfl⟩

end Generic

section Col

variable {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- **A column of `Ξ_f` against a vector vanishing on the coarse labels** returns its fine entry. -/
theorem col_tad (P : JLab N → T3) (hP : ∀ p, P (cl p) = 0) (a : FLab N) :
    (Sm fun i : JLab N => XF K X ![i, Lib.Graphs.jl a] * P i) ∧ ∑' i : JLab N, XF K X ![i, Lib.Graphs.jl a] * P i = P (Lib.Graphs.jl a) := by
  classical
  have h0 : ∀ i : JLab N, i ≠ Lib.Graphs.jl a → XF K X ![i, Lib.Graphs.jl a] * P i = 0 := fun i hi => by
    obtain ⟨j, α⟩ := i
    cases j with
    | inl e => rw [show ((Sum.inl e, α) : JLab N) = Lib.Graphs.jl (e, α) from rfl, XF_fine, if_neg fun q => hi (by rw [← q]; rfl), zero_mul]
    | inr f => rw [show ((Sum.inr f, α) : JLab N) = cl (f, α) from rfl, hP, mul_zero]
  refine ⟨summable_of_hasFiniteSupport ((Set.finite_singleton (Lib.Graphs.jl a)).subset fun i hi => ?_), ?_⟩
  · by_contra q
    exact hi ((congrArg n3 (h0 i q)).trans n3_zero)
  · rw [tsum_eq_single _ h0, XF_fine, if_pos rfl, one_mul]

end Col

section One

variable {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- **The first derivative of the Haar density of a coarse link vanishes at `0`**: `log Υ₋` is even. -/
theorem haar_one (f : Link ℤ) (t : ℝ) (v : Fin 1 → cpK K f → Lie N) :
    iteratedFDeriv ℝ 1 (fun u => hC X H f t (extK (cpK K f) u)) 0 v = 0 := by
  rw [iteratedFDeriv_one_apply, fderiv_eq_zero_of_even ?_]
  · rfl
  have h0 := hC_ev (K := K) (X := X) f H t
  have hneg : Tendsto (fun u : cpK K f → Lie N => -u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_neg (0 : cpK K f → Lie N))
  have hL : Tendsto (cL K f) (𝓝 0) (𝓝 0) := by
    have := (cL K f).continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [h0, hneg.eventually h0, hL.eventually (Metric.ball_mem_nhds 0 H.r_pos)] with u h1 h2 h3
  rw [h1, h2, map_neg, logUpsilonNeg_neg H h3]

variable {τ : ℝ} (hτ : CpTau K X τ)
include hτ

/-- **`𝒲'` against a column of `Ξ_f`** is `𝒲'` of the fine lattice. -/
theorem ret_one (a : FLab N) :
    (Sm fun i : Fin 1 → JLab N => (∏ r, XF K X ![i r, Lib.Graphs.jl a]) * wV K X W1 H i) ∧
      ∑' i : Fin 1 → JLab N, (∏ r, XF K X ![i r, Lib.Graphs.jl a]) * wV K X W1 H i = wF K X W1 H (fun _ => a : Fin 1 → FLab N) := by
  have h1 := sum_ext (K := K) (X := X) (m := 1) (wF K X W1 H) fun _ => a
  have h2 := sum_links (K := K) (X := X) (m := 0) (D := fun f => jT (hC X H f)) (fun f i r hr => jT_off (trm_haar f H) i hr)
    (fun _ => a) fun f => (jT_contr hτ (trm_haar (K := K) (X := X) f H) _).1
  simp only [wV_split W1 H, mul_add]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.1.summable.tsum_add h2.1.summable, h1.2, h2.2.2, tsum_congr fun f => (jT_contr hτ (trm_haar (K := K) (X := X) f H) _).2]
  refine (congrArg _ ((tsum_congr fun f => ?_).trans tsum_zero)).trans (add_zero _)
  exact (tT_congr (Eventually.of_forall fun t => haar_one H f t _)).trans ((tT_const 0).trans (zero_smul _ _))

end One

section Slice

/-- **A slice of a cubic vertex decays in the two free labels.** -/
theorem dd_slice {S : Type} {X : Lie N} {dS : SiteData S} {V : Unit → (Fin 3 → S × LieIdx N) → T3} (h : VOk X dS V) (hF : SOk dS)
    (hE : FinCell dS) (i : S × LieIdx N) : DD (wS dS) (wS dS) fun j k => V () ![i, j, k] := by
  obtain ⟨c, hc, C, hC, K, hb⟩ := h.dec_unif hF hE
  intro Q
  obtain ⟨A, hA0, hA⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) Q
  have hx := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos i.1)
  have hP : 0 ≤ C * (1 + enorm4 (dS.pos i.1)) ^ K := mul_nonneg hC (pow_nonneg (by linarith) _)
  have hW : 0 ≤ (1 + enorm4 (dS.pos i.1)) ^ Q := pow_nonneg (by linarith) _
  refine ⟨C * (1 + enorm4 (dS.pos i.1)) ^ K * ((1 + enorm4 (dS.pos i.1)) ^ Q * A) * ((1 + enorm4 (dS.pos i.1)) ^ Q * A),
    by positivity, fun j k => ?_⟩
  have e : (fun r => (![i.1, j.1, k.1] r, ![i.2, j.2, k.2] r)) = ![i, j, k] := by funext r; fin_cases r <;> rfl
  have b1 := hb () ![i.1, j.1, k.1] ![i.2, j.2, k.2] 0 1
  have b2 := hb () ![i.1, j.1, k.1] ![i.2, j.2, k.2] 0 2
  rw [e] at b1 b2
  replace b1 : n3 (V () ![i, j, k]) ≤ C * (1 + enorm4 (dS.pos i.1)) ^ K *
      Real.exp (-(c * enorm4 (dS.pos j.1 - dS.pos i.1))) := b1
  replace b2 : n3 (V () ![i, j, k]) ≤ C * (1 + enorm4 (dS.pos i.1)) ^ K *
      Real.exp (-(c * enorm4 (dS.pos k.1 - dS.pos i.1))) := b2
  have hj := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos j.1 - dS.pos i.1)
  have hk := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos k.1 - dS.pos i.1)
  have key : n3 (V () ![i, j, k]) ≤ C * (1 + enorm4 (dS.pos i.1)) ^ K *
      (Real.exp (-(c / 2 * enorm4 (dS.pos j.1 - dS.pos i.1))) * Real.exp (-(c / 2 * enorm4 (dS.pos k.1 - dS.pos i.1)))) := by
    rw [← Real.exp_add]
    rcases le_total (enorm4 (dS.pos k.1 - dS.pos i.1)) (enorm4 (dS.pos j.1 - dS.pos i.1)) with q | q
    · refine b1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP)
      nlinarith [mul_nonneg hc.le (sub_nonneg.2 q)]
    · refine b2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP)
      nlinarith [mul_nonneg hc.le (sub_nonneg.2 q)]
  have wt : ∀ l : S × LieIdx N, wS dS l ^ Q ≤ (1 + enorm4 (dS.pos i.1)) ^ Q *
      (A * Real.exp (c / 2 * enorm4 (dS.pos l.1 - dS.pos i.1))) := fun l => by
    have h1 := YMFlow.Lib.Ward.w_le_dd (dS.pos i.1) (dS.pos l.1)
    rw [YMFlow.Lib.Ward.dd_comm] at h1
    unfold YMFlow.Lib.Ward.dd at h1
    have h2 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos l.1 - dS.pos i.1)
    calc wS dS l ^ Q ≤ ((1 + enorm4 (dS.pos i.1)) * (1 + enorm4 (dS.pos l.1 - dS.pos i.1))) ^ Q :=
          pow_le_pow_left₀ (wS_one_le dS l |>.trans' zero_le_one) h1 Q
      _ = (1 + enorm4 (dS.pos i.1)) ^ Q * (1 + enorm4 (dS.pos l.1 - dS.pos i.1)) ^ Q := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA _ h2) hW
  have ex : ∀ r : ℝ, Real.exp (-(c / 2 * r)) * Real.exp (c / 2 * r) = 1 := fun r => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc n3 (V () ![i, j, k]) * (wS dS j ^ Q * wS dS k ^ Q) ≤ C * (1 + enorm4 (dS.pos i.1)) ^ K *
        (Real.exp (-(c / 2 * enorm4 (dS.pos j.1 - dS.pos i.1))) * Real.exp (-(c / 2 * enorm4 (dS.pos k.1 - dS.pos i.1)))) *
        (((1 + enorm4 (dS.pos i.1)) ^ Q * (A * Real.exp (c / 2 * enorm4 (dS.pos j.1 - dS.pos i.1)))) *
          ((1 + enorm4 (dS.pos i.1)) ^ Q * (A * Real.exp (c / 2 * enorm4 (dS.pos k.1 - dS.pos i.1))))) :=
        mul_le_mul key (mul_le_mul (wt j) (wt k) (pow_nonneg (wS_one_le dS k |>.trans' zero_le_one) _) (by positivity))
          (mul_nonneg (pow_nonneg (wS_one_le dS j |>.trans' zero_le_one) _) (pow_nonneg (wS_one_le dS k |>.trans' zero_le_one) _))
          (by positivity)
    _ = C * (1 + enorm4 (dS.pos i.1)) ^ K * ((1 + enorm4 (dS.pos i.1)) ^ Q * A) * ((1 + enorm4 (dS.pos i.1)) ^ Q * A) *
        ((Real.exp (-(c / 2 * enorm4 (dS.pos j.1 - dS.pos i.1))) * Real.exp (c / 2 * enorm4 (dS.pos j.1 - dS.pos i.1))) *
          (Real.exp (-(c / 2 * enorm4 (dS.pos k.1 - dS.pos i.1))) * Real.exp (c / 2 * enorm4 (dS.pos k.1 - dS.pos i.1)))) := by ring
    _ = _ := by rw [ex, ex, mul_one, mul_one]

end Slice

section Red

variable {α β : Type} {wJ : α → ℝ} {wF : β → ℝ}

/-- **The trace of `Ξ𝒢Ξ*` against a slice, summed against a column of `Ξ`** (finite support), is the trace of `𝒢` against the
contracted slice. -/
theorem tad_red (hJ : IsWt wJ) (hF : IsWt wF) {Xm : α → β → T3} {Gm : β → β → T3} {Φ : α → α → α → T3} (hX : LL wJ wF Xm)
    (hG : GG wF wF Gm) (hΦ : ∀ i, DD wJ wJ (Φ i)) (a : β) (S : Finset α) (hS : ∀ i ∉ S, Xm i a = 0) :
    (DD wF wF fun q p => ∑ i ∈ S, Xm i a * mm (tp Xm) (mm (Φ i) Xm) q p) ∧
      ∑' i, Xm i a * L (mm Xm (mm Gm (tp Xm))) (Φ i) = L Gm fun q p => ∑ i ∈ S, Xm i a * mm (tp Xm) (mm (Φ i) Xm) q p := by
  have hY : ∀ i, DD wF wF (mm (tp Xm) (mm (Φ i) Xm)) := fun i => hX.tp.mm_dd hF hJ hF ((hΦ i).mm_ll hJ hJ hF hX)
  have hY' : ∀ i ∈ S, DD wF wF fun q p => Xm i a * mm (tp Xm) (mm (Φ i) Xm) q p := fun i _ => (hY i).mul _ hF hF
  refine ⟨DD.sum hF hF S hY', ?_⟩
  rw [tsum_eq_sum fun i hi => by rw [hS i hi, zero_mul], L_sum hF hF S hG hY']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L_mul hF hF _ hG (hY i)]
  congr 1
  have hP : GG wF wJ (mm Gm (tp Xm)) := hG.mm_ll hF hF hJ hX.tp
  rw [← cyc3 hJ hJ hF hP (hΦ i) hX, cyc3' hF hF hJ hG hX.tp ((hΦ i).mm_ll hJ hJ hF hX)]

end Red

section Conc

variable {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- The entries of `Ξ_f` at a fine column. -/
theorem XF_lab (i : JLab N) (p : FLab N) : XF K X ![i, Lib.Graphs.jl p] = tl (XiF K X).lab i p :=
  kSlots_mk Function.injective_id Sum.inl_injective _ (s := i.1) (s' := p.1) rfl rfl

/-- **A column of `Ξ_f` has finitely many nonzero entries.** -/
theorem colS_fin (a : FLab N) : {i : JLab N | XF K X ![i, Lib.Graphs.jl a] ≠ 0}.Finite :=
  ((Set.finite_singleton (Lib.Graphs.jl a)).union (((cpK_fin K (.inl a.1)).prod (Set.finite_univ (α := LieIdx N))).image
    fun p => cl p)).subset fun i hi => by
    rcases XF_ne hi with h | ⟨f, h, hf⟩
    · exact Or.inl h
    · exact Or.inr ⟨(f, i.2), ⟨Finset.inl_mem_disjSum.2 hf, trivial⟩, Prod.ext h.symm rfl⟩

/-- The finite support of a column of `Ξ_f`. -/
@[expose] def colS (a : FLab N) : Finset (JLab N) := (colS_fin (K := K) (X := X) a).toFinset

theorem colS_off {a : FLab N} {i : JLab N} (h : i ∉ colS (K := K) (X := X) a) : tl (XiF K X).lab i a = 0 := by
  rw [← XF_lab]
  by_contra q
  exact h ((colS_fin a).mem_toFinset.2 q)

/-- The block `𝟙` on the coarse labels vanishes unless both labels are coarse. -/
theorem blk_fl (k j : JLab N) (h : (∃ p, k = Lib.Graphs.jl p) ∨ ∃ p, j = Lib.Graphs.jl p) :
    tl (TKer.jblock 0 0 0 TKer.one : TKer N JLink JLink).lab k j = 0 := by
  obtain ⟨k, α⟩ := k
  obtain ⟨j, β⟩ := j
  cases k with
  | inl e => cases j <;> exact T3.ext fun n => rfl
  | inr e =>
    cases j with
    | inl e' => exact T3.ext fun n => rfl
    | inr e' => rcases h with ⟨p, hp⟩ | ⟨p, hp⟩ <;> simp [Lib.Graphs.jl] at hp

theorem inr_cpK {g f : Link ℤ} (h : (Sum.inr g : JLink) ∈ cpK K f) : g = f :=
  Finset.mem_singleton.1 (Finset.inr_mem_disjSum.1 h)

variable {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) {τ : ℝ} (hτ : CpTau K X τ)
include hτ

/-- **The cubic vertex at two coarse labels vanishes.** -/
theorem phV_cc (i : JLab N) (q q' : FLab N) : phV K X W0 ![i, cl q, cl q'] = 0 := by
  obtain ⟨g, γ⟩ := q
  obtain ⟨g', δ⟩ := q'
  rw [phV_split W0 hτ, extS_cl (phF K X W0) (a := ![i, cl (g, γ), cl (g', δ)]) (r := 1) (p := (g, γ)) rfl, zero_add]
  refine (tsum_congr fun f => ?_).trans tsum_zero
  by_cases h1 : g = f
  · subst h1
    by_cases h2 : g' = g
    · subst h2
      exact cp_ggx hτ g' i γ δ
    · exact jT_off (trm_cp hτ g) _ (r := 2) fun q => h2 (inr_cpK q)
  · exact jT_off (trm_cp hτ f) _ (r := 1) fun q => h1 (inr_cpK q)

/-- **The slice of the cubic vertex contracted with three columns of `Ξ_f`** is the cubic vertex of the fine lattice. -/
theorem Z_eq (a q p : FLab N) : ∑ i ∈ colS (K := K) (X := X) a, tl (XiF K X).lab i a *
    mm (tp (tl (XiF K X).lab)) (mm (fun j k => phV K X W0 ![i, j, k]) (tl (XiF K X).lab)) q p = phF K X W0 ![a, q, p] := by
  classical
  have e1 : ∀ i, mm (tp (tl (XiF K X).lab)) (mm (fun j k => phV K X W0 ![i, j, k]) (tl (XiF K X).lab)) q p =
      ∑ j ∈ colS (K := K) (X := X) q, tl (XiF K X).lab j q *
        ∑ k ∈ colS (K := K) (X := X) p, phV K X W0 ![i, j, k] * tl (XiF K X).lab k p := fun i => by
    show ∑' j, tl (XiF K X).lab j q * ∑' k, phV K X W0 ![i, j, k] * tl (XiF K X).lab k p = _
    rw [tsum_eq_sum fun j hj => by rw [colS_off hj, zero_mul]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_sum fun k hk => by rw [colS_off hk, mul_zero]]
  simp only [e1]
  rw [← (ret_three W0 hτ ![a, q, p]).2]
  have hT : ∀ x : Fin 3 → JLab N, x ∉ ((colS (K := K) (X := X) a ×ˢ (colS (K := K) (X := X) q ×ˢ colS (K := K) (X := X) p)).image
      fun t : JLab N × JLab N × JLab N => (![t.1, t.2.1, t.2.2] : Fin 3 → JLab N)) →
      (∏ r, XF K X ![x r, Lib.Graphs.jl (![a, q, p] r)]) * phV K X W0 x = 0 := fun x hx => by
    by_cases h0 : x 0 ∈ colS (K := K) (X := X) a
    · by_cases h1 : x 1 ∈ colS (K := K) (X := X) q
      · by_cases h2 : x 2 ∈ colS (K := K) (X := X) p
        · refine absurd (Finset.mem_image.2 ⟨(x 0, x 1, x 2), Finset.mem_product.2 ⟨h0, Finset.mem_product.2 ⟨h1, h2⟩⟩, ?_⟩) hx
          funext r; fin_cases r <;> rfl
        · rw [Finset.prod_eq_zero (Finset.mem_univ 2) ((XF_lab (x 2) p).trans (colS_off h2)), zero_mul]
      · rw [Finset.prod_eq_zero (Finset.mem_univ 1) ((XF_lab (x 1) q).trans (colS_off h1)), zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ 0) ((XF_lab (x 0) a).trans (colS_off h0)), zero_mul]
  rw [tsum_eq_sum hT, Finset.sum_image fun t _ t' _ h => ?_]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_three]
    show _ = XF K X ![i, Lib.Graphs.jl a] * XF K X ![j, Lib.Graphs.jl q] * XF K X ![k, Lib.Graphs.jl p] * phV K X W0 ![i, j, k]
    rw [XF_lab, XF_lab, XF_lab]
    ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    exact Prod.ext h0 (Prod.ext h1 h2)

/-- **The cubic-vertex part of the tadpole of `(𝒢₋,𝒩₋)` against a column of `Ξ_f`** is that of the fine lattice. -/
theorem phi_part {Gf : TKer N (Link ℤ) (Link ℤ)} (hX : LL (wS (jointLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (XiF K X).lab))
    (hG : GG (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl Gf.lab)) (a : FLab N) :
    ∑' i : JLab N, XF K X ![i, Lib.Graphs.jl a] * ∑' p : JLab N × JLab N, tl (Gminus K X Gf).lab p.1 p.2 * phV K X W0 ![i, p.2, p.1] =
      ∑' p : FLab N × FLab N, tl Gf.lab p.1 p.2 * phF K X W0 ![a, p.2, p.1] := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hJ : IsWt (wS (N := N) (jointLinkSites K.b)) := isWt_joint hb
  have hF : IsWt (wS (N := N) (fineLinkSites K.b)) := YMFlow.Lib.Resolvent.isWt_fineLink hb
  have hΦ : ∀ i, DD (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) fun j k => phV K X W0 ![i, j, k] := fun i =>
    dd_slice (vok_jointPhiVert K X W0 2) (sok_jointLink hb) (finCell_jointLink hb) i
  have hP : GG (wS (fineLinkSites K.b)) (wS (jointLinkSites K.b)) (mm (tl Gf.lab) (tp (tl (XiF K X).lab))) :=
    hG.mm_ll hF hF hJ hX.tp
  have n1 : NN Gf (XiF K X).adj := fun p q => nn_vg_vd hF (hG.row hF p) (hX.row hJ q)
  have m1 : tl (Gf.mul (XiF K X).adj).lab = mm (tl Gf.lab) (tp (tl (XiF K X).lab)) := by rw [NN.mul_lab n1, adj_lab]
  have n2 : NN (XiF K X) (Gf.mul (XiF K X).adj) := fun p q => by
    rw [m1]; exact nn_vd_vg hF (hX.row hJ p) (hP.col hJ q)
  have m2 : tl (Gminus K X Gf).lab = fun k j => mm (tl (XiF K X).lab) (mm (tl Gf.lab) (tp (tl (XiF K X).lab))) k j +
      tl (TKer.jblock 0 0 0 TKer.one : TKer N JLink JLink).lab k j := by
    show (fun k j => tl ((XiF K X).mul (Gf.mul (XiF K X).adj)).lab k j + _) = _
    rw [NN.mul_lab n2, m1]
    rfl
  have hM : GG (wS (jointLinkSites K.b)) (wS (jointLinkSites K.b)) (mm (tl (XiF K X).lab) (mm (tl Gf.lab) (tp (tl (XiF K X).lab)))) :=
    hX.mm_gg hJ hF hJ hP
  have e1 : ∀ i, ∑' p : JLab N × JLab N, tl (Gminus K X Gf).lab p.1 p.2 * phV K X W0 ![i, p.2, p.1] =
      L (mm (tl (XiF K X).lab) (mm (tl Gf.lab) (tp (tl (XiF K X).lab)))) fun j k => phV K X W0 ![i, j, k] := fun i => by
    rw [L_eq hJ hJ hM (hΦ i), m2]
    refine tsum_congr fun p => ?_
    rw [add_mul]
    refine (add_eq_left).2 ?_
    obtain ⟨⟨k, α⟩, ⟨j, β⟩⟩ := p
    dsimp only
    cases k with
    | inl e => rw [blk_fl (Sum.inl e, α) (j, β) (.inl ⟨(e, α), rfl⟩), zero_mul]
    | inr e =>
      cases j with
      | inl e' => rw [blk_fl (Sum.inr e, α) (Sum.inl e', β) (.inr ⟨(e', β), rfl⟩), zero_mul]
      | inr e' => exact (congrArg _ (phV_cc W0 hτ _ (e', β) (e, α))).trans (mul_zero _)
  simp only [e1, XF_lab]
  obtain ⟨hZ, hR⟩ := tad_red hJ hF hX hG hΦ a (colS (K := K) (X := X) a) fun i hi => colS_off hi
  rw [hR, L_eq hF hF hG hZ]
  exact tsum_congr fun p => by rw [Z_eq W0 hτ]

end Conc

section Ghost

variable {ε : ℝ} {K : Construction N ε} {X : Lie N}

theorem fin1_eq (i : JLab N) : (![i] : Fin 1 → JLab N) = fun r => ((fun _ : Fin 1 => i.1) r, (fun _ : Fin 1 => i.2) r) := by
  funext r; fin_cases r; rfl

/-- `𝒟_i(k,φ) = 0` unless `i` and `k` are on the same link. -/
theorem dker_off {i k : JLab N} (φ : GLab N) (h : i.1 ≠ k.1) :
    T3.mk (fun n => jointDker K.b X ![i] n k.1 φ.1 k.2 φ.2) = 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [tT_jointDker hb X ![i] k φ, fin1_eq i]
  exact (tT_congr (Eventually.of_forall fun t => (gvf_joint hb X).off_link _ _ k φ t (r := 0) h)).trans
    ((tT_const 0).trans (zero_smul _ _))

/-- **The ghost trace of `𝒩₋` vanishes at the coarse labels.** -/
theorem ghost_cl (Nf : TKer N (Pt ℤ) (Link ℤ)) (q : FLab N) :
    ∑' p : GLab N × JLab N, tl (Nminus Nf).lab p.1 p.2 * T3.mk (fun n => jointDker K.b X ![cl q] n p.2.1 p.1.1 p.2.2 p.1.2) = 0 := by
  refine (tsum_congr fun p => ?_).trans tsum_zero
  obtain ⟨φ, ⟨k, β⟩⟩ := p
  dsimp only
  cases k with
  | inl e => rw [dker_off (i := cl q) (k := (Sum.inl e, β)) φ (by simp [cl]), mul_zero]
  | inr e => rw [show tl (Nminus Nf).lab φ (Sum.inr e, β) = 0 from T3.ext fun n => rfl, zero_mul]

/-- **The ghost trace of `𝒩₋` at a fine label** is that of the fine lattice. -/
theorem ghost_fl (Nf : TKer N (Pt ℤ) (Link ℤ)) (a : FLab N)
    (hs : Sm fun p : GLab N × JLab N => tl (Nminus Nf).lab p.1 p.2 * T3.mk (fun n => jointDker K.b X ![Lib.Graphs.jl a] n p.2.1 p.1.1 p.2.2 p.1.2)) :
    (Sm fun p : GLab N × FLab N => tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n)) ∧
    ∑' p : GLab N × JLab N, tl (Nminus Nf).lab p.1 p.2 * T3.mk (fun n => jointDker K.b X ![Lib.Graphs.jl a] n p.2.1 p.1.1 p.2.2 p.1.2) =
      ∑' p : GLab N × FLab N, tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) := by
  have hg : Function.Injective fun p : GLab N × FLab N => (p.1, Lib.Graphs.jl p.2) := fun p p' h => by
    simp only [Prod.mk.injEq, Lib.Graphs.jl] at h
    exact Prod.ext h.1 (Prod.ext (Sum.inl_injective h.2.1) h.2.2)
  have ea : (fun r => Lib.Graphs.jl ((![a] : Fin 1 → FLab N) r)) = ![Lib.Graphs.jl a] := by funext r; fin_cases r; rfl
  have e : ∀ p : GLab N × FLab N, tl (Nminus Nf).lab (p.1, Lib.Graphs.jl p.2).1 (p.1, Lib.Graphs.jl p.2).2 *
      T3.mk (fun n => jointDker K.b X ![Lib.Graphs.jl a] n (p.1, Lib.Graphs.jl p.2).2.1 (p.1, Lib.Graphs.jl p.2).1.1 (p.1, Lib.Graphs.jl p.2).2.2 (p.1, Lib.Graphs.jl p.2).1.2) =
      tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) := fun p => by
    refine congrArg₂ (· * ·) (T3.ext fun n => rfl) (T3.ext fun n => ?_)
    show jointDker K.b X ![Lib.Graphs.jl a] n (Sum.inl p.2.1) p.1.1 p.2.2 p.1.2 = Dker (fineX K.b X) ![a] n p.2.1 p.1.1 p.2.2 p.1.2
    rw [← ea, jointDker_inl]
  have hsup : (Function.support fun p : GLab N × JLab N => tl (Nminus Nf).lab p.1 p.2 *
      T3.mk (fun n => jointDker K.b X ![Lib.Graphs.jl a] n p.2.1 p.1.1 p.2.2 p.1.2)) ⊆ Set.range fun p : GLab N × FLab N => (p.1, Lib.Graphs.jl p.2) := by
    intro p hp
    obtain ⟨φ, ⟨k, β⟩⟩ := p
    cases k with
    | inl e => exact ⟨(φ, (e, β)), rfl⟩
    | inr e =>
      refine absurd ?_ hp
      show tl (Nminus Nf).lab φ (Sum.inr e, β) * _ = 0
      rw [show tl (Nminus Nf).lab φ (Sum.inr e, β) = 0 from T3.ext fun n => rfl, zero_mul]
  refine ⟨?_, ?_⟩
  · have := hs.comp_injective hg
    exact this.congr fun p => congrArg n3 (e p)
  · rw [← hg.tsum_eq hsup]
    exact tsum_congr e

end Ghost

section Assemble

variable {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {τ : ℝ} (hτ : CpTau K X τ)
include hτ

/-- The fine cubic vertex at a fixed label decays in the other two. -/
theorem dd_phF (hX : LL (wS (jointLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (XiF K X).lab)) (a : FLab N) :
    DD (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) fun q p => phF K X W0 ![a, q, p] := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hJ : IsWt (wS (N := N) (jointLinkSites K.b)) := isWt_joint hb
  have hF : IsWt (wS (N := N) (fineLinkSites K.b)) := YMFlow.Lib.Resolvent.isWt_fineLink hb
  have h := (tad_red hJ hF hX ((DD.zero (w := wS (fineLinkSites K.b)) (v := wS (fineLinkSites K.b))).gg hF hF)
    (fun i => dd_slice (vok_jointPhiVert K X W0 2) (sok_jointLink hb) (finCell_jointLink hb) i) a (colS (K := K) (X := X) a)
    fun i hi => colS_off hi).1
  exact (funext fun q => funext fun p => Z_eq W0 hτ a q p : (fun q p => _) = fun q p => phF K X W0 ![a, q, p]) ▸ h


/-- `𝒲'` of the joint space against a column of `Ξ_f`, as a finite sum. -/
theorem w_col (a : FLab N) : ∑ i ∈ colS (K := K) (X := X) a, XF K X ![i, Lib.Graphs.jl a] * T3.mk ((jointSpace K W0 X W1 H).wV 1 ![i]) =
    wF K X W1 H ![a] := by
  have e1 := (ret_one W1 H hτ a).2
  have hg : Function.Injective fun i : JLab N => (fun _ : Fin 1 => i) := fun i j h => congrFun h 0
  have hsup : (Function.support fun x : Fin 1 → JLab N => (∏ r, XF K X ![x r, Lib.Graphs.jl a]) * wV K X W1 H x) ⊆
      Set.range fun i : JLab N => (fun _ : Fin 1 => i) := fun x _ => ⟨x 0, funext fun r => by fin_cases r; rfl⟩
  rw [← hg.tsum_eq hsup, tsum_eq_sum (s := colS (K := K) (X := X) a) fun i hi => by
    rw [Fin.prod_univ_one, XF_lab, colS_off hi, zero_mul]] at e1
  rw [Lib.Taylor.fin1_eq a, ← e1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_one]
  show _ * T3.mk (jointWVert K W1 H X ![i]) = _ * T3.mk (jointWVert K W1 H X fun _ => i)
  rw [Lib.Taylor.fin1_eq i]

/-- **The tadpole of `(𝒢₋,𝒩₋)` at a fine label is the tadpole of the fine lattice** (B:605), given that it vanishes at the
coarse labels (`Lib.Ward.tadpole_joint_coarse`). -/
theorem tad_minus {Gf : TKer N (Link ℤ) (Link ℤ)} {Nf : TKer N (Pt ℤ) (Link ℤ)}
    (hX : LL (wS (jointLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (XiF K X).lab))
    (hG : GG (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl Gf.lab)) {ψ : (Dir → ℝ) → ℝ}
    (habs : (jointSpace K W0 X W1 H).AbsConv (Gminus K X Gf).lab (Nminus Nf).lab ψ)
    (hc : ∀ (p : FLab N) (n : Fin 3), (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab (cl p) n = 0)
    (a : FLab N) :
    T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab (Lib.Graphs.jl a) n) =
      T3.mk (fun n => tadpole W0.toLocalTerms W1.toLocalTerms H (fineX K.b X) Gf Nf a n) := by
  classical
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hF : IsWt (wS (N := N) (fineLinkSites K.b)) := YMFlow.Lib.Resolvent.isWt_fineLink hb
  have hS := fun i => tad_sm (jointSpace K W0 X W1 H) _ _ habs i
  have h1' := sm_tr hF hF hG (dd_phF W0 hτ hX a)
  have t1 : ∀ p : FLab N × FLab N, tl Gf.labFF p.1 p.2 = tl Gf.lab p.1 p.2 := fun p => rfl
  have t2 : ∀ p : FLab N × FLab N, T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).phiV 3 ![a, p.2, p.1]) =
      phF K X W0 ![a, p.2, p.1] := fun p => rfl
  have t3 : ∀ p : GLab N × FLab N, tl Nf.labGF p.1 p.2 = tl Nf.lab p.1 p.2 := fun p => rfl
  have t4 : ∀ p : GLab N × FLab N, T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).dV 1 ![a] p.2 p.1) =
      T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) := fun p => rfl
  have h1 : Sm fun p : FLab N × FLab N => tl Gf.labFF p.1 p.2 *
      T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).phiV 3 ![a, p.2, p.1]) := by
    have e : (fun p : FLab N × FLab N => tl Gf.labFF p.1 p.2 *
        T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).phiV 3 ![a, p.2, p.1])) =
        fun p => tl Gf.lab p.1 p.2 * phF K X W0 ![a, p.2, p.1] := funext fun p => by rw [t1, t2]
    rw [e]; exact h1'
  have hgh := ghost_fl Nf a (hS (Lib.Graphs.jl a)).2
  have h2 : Sm fun p : GLab N × FLab N => tl Nf.labGF p.1 p.2 *
      T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).dV 1 ![a] p.2 p.1) := by
    have e : (fun p : GLab N × FLab N => tl Nf.labGF p.1 p.2 *
        T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).dV 1 ![a] p.2 p.1)) =
        fun p => tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) := funext fun p => by rw [t3, t4]
    rw [e]; exact hgh.1
  have r2 : ∑' p : FLab N × FLab N, tl Gf.labFF p.1 p.2 *
      T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).phiV 3 ![a, p.2, p.1]) =
      ∑' p : FLab N × FLab N, tl Gf.lab p.1 p.2 * phF K X W0 ![a, p.2, p.1] := tsum_congr fun p => by rw [t1, t2]
  have r3 : ∑' p : GLab N × FLab N, tl Nf.labGF p.1 p.2 *
      T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).dV 1 ![a] p.2 p.1) =
      ∑' p : GLab N × FLab N, tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) :=
    tsum_congr fun p => by rw [t3, t4]
  have r1 : T3.mk ((oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).wV 1 ![a]) = wF K X W1 H ![a] := rfl
  have eT : T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab (Lib.Graphs.jl a) n) =
      ∑ i ∈ colS (K := K) (X := X) a, XF K X ![i, Lib.Graphs.jl a] *
        T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab i n) := by
    rw [← (col_tad (K := K) (X := X) (fun i => T3.mk fun n => (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab i n)
      (fun p => T3.ext fun n => hc p n) a).2]
    exact tsum_eq_sum fun i hi => by rw [XF_lab, colS_off hi, zero_mul]
  have eS : ∀ i, XF K X ![i, Lib.Graphs.jl a] * T3.mk (fun n => (jointSpace K W0 X W1 H).tadpole (Gminus K X Gf).lab (Nminus Nf).lab i n) =
      XF K X ![i, Lib.Graphs.jl a] * T3.mk ((jointSpace K W0 X W1 H).wV 1 ![i]) +
        (1 / 2 : ℝ) • (XF K X ![i, Lib.Graphs.jl a] * ∑' p : JLab N × JLab N, tl (Gminus K X Gf).lab p.1 p.2 *
          T3.mk ((jointSpace K W0 X W1 H).phiV 3 ![i, p.2, p.1])) -
        XF K X ![i, Lib.Graphs.jl a] * ∑' p : GLab N × JLab N, tl (Nminus Nf).lab p.1 p.2 *
          T3.mk ((jointSpace K W0 X W1 H).dV 1 ![i] p.2 p.1) := fun i => by
    rw [tad_T3 _ _ _ i (hS i).1 (hS i).2, mul_sub, mul_add, mul_smul_comm]
  have eΦ : ∑ i ∈ colS (K := K) (X := X) a, XF K X ![i, Lib.Graphs.jl a] * ∑' p : JLab N × JLab N, tl (Gminus K X Gf).lab p.1 p.2 *
      T3.mk ((jointSpace K W0 X W1 H).phiV 3 ![i, p.2, p.1]) =
      ∑' p : FLab N × FLab N, tl Gf.lab p.1 p.2 * phF K X W0 ![a, p.2, p.1] := by
    refine Eq.trans ?_ (phi_part W0 hτ hX hG a)
    exact (tsum_eq_sum fun i hi => by rw [XF_lab, colS_off hi, zero_mul]).symm
  have eG : ∑ i ∈ colS (K := K) (X := X) a, XF K X ![i, Lib.Graphs.jl a] * ∑' p : GLab N × JLab N, tl (Nminus Nf).lab p.1 p.2 *
      T3.mk ((jointSpace K W0 X W1 H).dV 1 ![i] p.2 p.1) =
      ∑' p : GLab N × FLab N, tl Nf.lab p.1 p.2 * T3.mk (fun n => (Dker (fineX K.b X) ![a]).entFG p.2 p.1 n) := by
    have c := (col_tad (K := K) (X := X) (fun i => ∑' p : GLab N × JLab N, tl (Nminus Nf).lab p.1 p.2 *
      T3.mk (fun n => jointDker K.b X ![i] n p.2.1 p.1.1 p.2.2 p.1.2)) (fun q => ghost_cl Nf q) a).2
    rw [tsum_eq_sum (s := colS (K := K) (X := X) a) fun i hi => by rw [XF_lab, colS_off hi, zero_mul]] at c
    exact c.trans hgh.2
  show _ = T3.mk (fun n => (oneLattice W0.toLocalTerms W1.toLocalTerms H (fineX K.b X)).tadpole Gf.labFF Nf.labGF a n)
  rw [tad_T3 _ _ _ a h1 h2, r1, r2, r3, eT, Finset.sum_congr rfl fun i _ => eS i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum, w_col W0 W1 H hτ a, eΦ, eG]

end Assemble

section Zero

variable {ε : ℝ} {K : Construction N ε} {X : Lie N}

/-- **The tadpole of `(𝒢₋,𝒩₋)` vanishes at the fine labels** (B:605): it is the tadpole of the fine lattice, that is the one-lattice
tadpole for `X` of the pair of l.kernels at `bR`, scaled by `b^{-2n}`, which vanishes by l.ward. -/
theorem tad_minus_zero (hW : Ward.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) (hX1 : ‖X‖ = 1) (H : HaarChart N)
    {τ : ℝ} (hτ : CpTau K X τ) (J : JointData N) (R : ℝ)
    (hpair : IsPair (Fd.Winf 0).toLocalTerms X (J.Gc (K.b * R)) ((J.Sc (K.b * R)).mul (Dker0 X).adj))
    (hX : LL (wS (jointLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (XiF K X).lab))
    (hG : GG (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (J.Gf K.b (K.b * R)).lab)) {ψ : (Dir → ℝ) → ℝ}
    (habs : (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).AbsConv (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab ψ)
    (hc : ∀ (p : FLab N) (n : Fin 3),
      (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab (cl p) n = 0)
    (a : FLab N) (n : Fin 3) :
    (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).tadpole (J.pairMinus K X R).1.lab (J.pairMinus K X R).2.lab (Lib.Graphs.jl a) n = 0 := by
  have h := congrArg (fun z : T3 => z n) (tad_minus (Fd.Winf 0) (Fd.Winf 1) H hτ hX hG habs hc a)
  refine h.trans ?_
  show tadpole (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H (fineX K.b X) ((J.Gc (K.b * R)).fluxScale K.b)
    (((J.Sc (K.b * R)).fluxScale K.b).mul (Dker0 (fineX K.b X)).adj) a n = 0
  rw [YMFlow.Lib.Gaussian.Dker0_fineX, YMFlow.Lib.Gaussian.fluxScale_adj, YMFlow.Lib.Gaussian.fluxScale_mul, tadpole_fineX, (hW q hq Fd X hX1 H).1 _ _ hpair a n, mul_zero]

end Zero

end YMFlow.M3.Proofs.Ends
