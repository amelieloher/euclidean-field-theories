module

public import YMFlow.M3.Proofs.Compare.Tp

/-!
# l.compare, Step 1 (B:722): the derivative of `½⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩`

The tadpole of `(𝒢_ϑ,𝒩_ϑ)` is affine in `ϑ` with the slope `𝒦𝔟(ℳ₁)` (l.ward, `tad_formula`, `tad_affine`), so the term
`⟨𝔭_ϑ,𝒢∘𝔭_ϑ⟩` of `𝒱_R` is a quadratic polynomial in `ϑ` whose derivative at `θ` is `2⟨𝔭_θ,𝒢∘𝒦𝔟(ℳ₁)⟩ = 2⟨𝔭_θ,𝔟(ℳ₁)⟩`
per cell (`𝒢∘` is self-adjoint and covariant; `step1_cs`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-! ## Pairings: linearity and symmetry -/

theorem cs_comm (u v : Vx N) : cs b u v = cs b v u := by
  unfold cs cut
  refine tsum_congr fun x => ?_
  split_ifs
  · exact mul_comm _ _
  · simp

theorem cs_lin_r (hb : 0 < b) (u : Vx N) {a c : Vx N} (ga : Vg (wJ b) a) (gc : Vg (wJ b) c) (h : ℝ) :
    cs b u (fun x => a x + h • c x) = cs b u a + h • cs b u c := by
  unfold cs
  have s1 := sm_vd_vg (isWt_J hb) (vd_cut hb u) ga
  have s2 := sm_vd_vg (isWt_J hb) (vd_cut hb u) gc
  rw [← s2.summable.tsum_const_smul h, ← s1.summable.tsum_add (s2.summable.const_smul h)]
  exact tsum_congr fun x => by rw [mul_add, mul_smul_comm]

theorem cs_lin_l (hb : 0 < b) {a c : Vx N} (w : Vx N) (gw : Vg (wJ b) w) (h : ℝ) :
    cs b (fun x => a x + h • c x) w = cs b a w + h • cs b c w := by
  unfold cs
  have s1 := sm_vd_vg (isWt_J hb) (vd_cut hb a) gw
  have s2 := sm_vd_vg (isWt_J hb) (vd_cut hb c) gw
  rw [← s2.summable.tsum_const_smul h, ← s1.summable.tsum_add (s2.summable.const_smul h)]
  refine tsum_congr fun x => ?_
  unfold cut
  split_ifs
  · rw [add_mul, smul_T3, smul_T3, mul_assoc]
  · simp

theorem av_lin (hb : 0 < b) {A : Mx N} (hA : ED b A) {a c : Vx N} (ga : Vg (wJ b) a) (gc : Vg (wJ b) c) (h : ℝ) :
    av A (fun x => a x + h • c x) = fun x => av A a x + h • av A c x := by
  funext x
  unfold av
  have s1 := sm_row hb hA ga x
  have s2 := sm_row hb hA gc x
  rw [← s2.summable.tsum_const_smul h, ← s1.summable.tsum_add (s2.summable.const_smul h)]
  exact tsum_congr fun y => by rw [mul_add, mul_smul_comm]

theorem vg_lin {a c : Vx N} (ga : Vg (wJ b) a) (gc : Vg (wJ b) c) (h : ℝ) : Vg (wJ b) fun x => a x + h • c x := by
  obtain ⟨K, C, hC, h1⟩ := ga
  obtain ⟨K', C', hC', h2⟩ := gc
  refine ⟨K + K', C + |h| * C', by positivity, fun x => ?_⟩
  have w1 : 1 ≤ wJ b x := wS_one_le _ _
  have a1 : wJ b x ^ K ≤ wJ b x ^ (K + K') := pow_le_pow_right₀ w1 (by omega)
  have a2 : wJ b x ^ K' ≤ wJ b x ^ (K + K') := pow_le_pow_right₀ w1 (by omega)
  calc n3 (a x + h • c x) ≤ n3 (a x) + |h| * n3 (c x) := (n3_add_le _ _).trans (by rw [n3_smul])
    _ ≤ C * wJ b x ^ K + |h| * (C' * wJ b x ^ K') :=
        add_le_add (h1 x) (mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg h))
    _ ≤ C * wJ b x ^ (K + K') + |h| * (C' * wJ b x ^ (K + K')) :=
        add_le_add (mul_le_mul_of_nonneg_left a1 hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 hC') (abs_nonneg h))
    _ = (C + |h| * C') * wJ b x ^ (K + K') := by ring

/-- **The quadratic form along a line.** -/
theorem cs_quad (hb : 0 < b) {A : Mx N} (hA : ED b A) {u v : Vx N} (gu : Vg (wJ b) u) (gv : Vg (wJ b) v) (h : ℝ) :
    cs b (fun x => u x + h • v x) (av A fun x => u x + h • v x) =
      cs b u (av A u) + h • (cs b u (av A v) + cs b v (av A u)) + h ^ 2 • cs b v (av A v) := by
  have gAu := vg_av hb hA gu
  have gAv := vg_av hb hA gv
  rw [av_lin hb hA gu gv, cs_lin_l hb _ (vg_lin gAu gAv h), cs_lin_r hb u gAu gAv, cs_lin_r hb v gAu gAv]
  simp only [smul_add, smul_smul, pow_two]
  abel

/-- The derivative of a quadratic polynomial written around `θ`. -/
theorem hasDerivAt_quad {f : ℝ → ℝ} {θ A B C : ℝ} (hf : ∀ ϑ, f ϑ = A + (ϑ - θ) * B + (ϑ - θ) ^ 2 * C) :
    HasDerivAt f B θ := by
  have e : f = fun ϑ => A + (ϑ - θ) * B + (ϑ - θ) ^ 2 * C := funext hf
  rw [e]
  have h1 : HasDerivAt (fun ϑ : ℝ => ϑ - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
  have h2 := ((h1.mul_const B).const_add A).add ((h1.pow 2).mul_const C)
  refine h2.congr_deriv ?_
  simp

/-- **The derivative of the pairing along a line**, for a self-adjoint covariant `A`. -/
theorem hasDerivAt_cs {X : Lie N} (hb : 0 < b) {A : Mx N} (hA : ED b A) (cA : Cv2 X b A) (sA : tp A = A)
    {U : ℝ → Vx N} {v : Vx N} {θ : ℝ} (hU : ∀ ϑ, U ϑ = fun x => U θ x + (ϑ - θ) • v x) (gu : Vg (wJ b) (U θ))
    (gv : Vg (wJ b) v) (cu : Cv1 X b (U θ)) (cv : Cv1 X b v) (n : Fin 3) :
    HasDerivAt (fun ϑ => cs b (U ϑ) (av A (U ϑ)) n) (2 * cs b (U θ) (av A v) n) θ := by
  have e : cs b v (av A (U θ)) = cs b (U θ) (av A v) := by
    rw [cs_move hb cv cu cA hA gv gu, sA, cs_comm]
  refine hasDerivAt_quad (A := cs b (U θ) (av A (U θ)) n) (C := cs b v (av A v) n) fun ϑ => ?_
  rw [hU ϑ, cs_quad hb hA gu gv, e]
  simp only [T3.add_ap, T3.smul_ap]
  ring


/-! ## The tadpole of `(𝒢_ϑ,𝒩_ϑ)` -/

theorem wardBg_smul {Fs Gs C CG : Type} (S : LoopGauge (Fs × LieIdx N) (Gs × LieIdx N) C CG) (M : TKer N Gs Fs)
    (c : ℝ) (j : Fs × LieIdx N) (n : Fin 3) : wardBg S (c • M).lab j n = c * wardBg S M.lab j n := by
  unfold wardBg
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [T3.coefProd_two, T3.coefProd_two]
  have e : (T3.mk fun m => (c • M).lab m p.2 p.1) = c • T3.mk fun m => M.lab m p.2 p.1 := rfl
  rw [e, mul_smul_comm]
  rfl

section Joint

variable {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}

/-- `𝒦𝔟(ℳ)` on the joint labels. -/
theorem av_Kj (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N) {M : TKer N (Pt ℤ) JLink}
    (hM : M.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b)) (hMc : M.CommColourX X)
    (hMp : M.PolyGrowth (finePtSites K.b) (jointLinkSites K.b)) (l : JLink) (α : LieIdx N) (n : Fin 3) :
    av (emb Sum.inl Sum.inl (jointKker K W0 X)) (bV K.b X M) (Sum.inl l, α) n =
      ∑' j : JLab N, coefProd ![fun m => (jointKker K W0 X).lab m (l, α) j,
        wardBg (jointSpace K W0 X W1 H).toLoopGauge M.lab j] n := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vβ := vok_wardBg K X hM hMc hMp
  have sm := sm_row hb (ed_Kj (K := K) (W0 := W0) (X := X)) (vg_vv hb vβ) (Sum.inl l, α)
  have e1 : av (emb Sum.inl Sum.inl (jointKker K W0 X)) (bV K.b X M) (Sum.inl l, α) =
      ∑' j : JLab N, tl (jointKker K W0 X).lab (l, α) j * bV K.b X M (Sum.inl j.1, j.2) := by
    unfold av
    rw [tsum_img Sum.inl_injective fun y hy => by rw [emb_off_r _ _ hy, zero_mul]]
    exact tsum_congr fun j => by rw [emb_at Sum.inl_injective Sum.inl_injective]
  have sm' := sm.comp_inj (g := fun j : JLab N => ((Sum.inl j.1, j.2) : JSlot N))
    (fun j j' h => Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  rw [e1, T3.tsum_apply]
  · refine tsum_congr fun j => ?_
    rw [T3.coefProd_two]
    show (tl (jointKker K W0 X).lab (l, α) j * bV K.b X M (Sum.inl j.1, j.2)) n = _
    rw [show bV K.b X M (Sum.inl j.1, j.2) = T3.mk (fun n => wardBg (jointSpace K W0 X W1 H).toLoopGauge M.lab j n) from
      (wardBg_trc K X W0 W1 H hM hMc hMp j).symm]
    rfl
  · refine sm'.summable.congr fun j => ?_
    simp only [emb_at Sum.inl_injective Sum.inl_injective]

end Joint

end YMFlow.M3.Proofs.Compare
