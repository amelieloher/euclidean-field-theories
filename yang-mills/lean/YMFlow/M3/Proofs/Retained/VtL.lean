module

public import YMFlow.M3.Proofs.Retained.MixC

/-!
# x.retained, stage E6: the vertices of `Φ` along a sequence of tori

`VT_fine`: with fine slots only, the vertex in the chart of the joint fields is the vertex `vPhi` of the library. `VT_VL`: the vertices of every
order `1 ≤ d ≤ 7` are of the class `VL`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open YMFlow.Lib.OneStep (piX)
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

section One

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {Lc : ℕ+} {ρ : ℝ}

/-- Fine labels as joint labels. -/
def inlT (K : Construction N ε) (Lc : ℕ+) (i : FLabT (K.fineSide Lc) N) : JT K Lc := (.inl i.1, i.2)

/-- The slice in the joint fields. -/
def sliceJ (K : Construction N ε) (Lc : ℕ+) {d : ℕ} (is : Fin d → JT K Lc) : (Fin d → ℝ) →L[ℝ] XT K Lc :=
  ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) r).smulRight (eJ K Lc (is r))

theorem sliceJ_apply {d : ℕ} (is : Fin d → JT K Lc) (t : Fin d → ℝ) : sliceJ K Lc is t = ∑ r, t r • eJ K Lc (is r) := by
  simp [sliceJ]

theorem sliceJ_single {d : ℕ} (is : Fin d → JT K Lc) (r : Fin d) : sliceJ K Lc is (Pi.single r 1) = eJ K Lc (is r) := by
  rw [sliceJ_apply, Finset.sum_eq_single r (fun r' _ h' => by simp [h']) (by simp)]; simp

theorem sliceJ_fine {d : ℕ} {js : Fin d → FLabT (K.fineSide Lc) N} (hf : ∀ r, ¬ inTreeT K.b (js r).1) (t : Fin d → ℝ) :
    extL K.b (K.fineSide Lc) (sliceJ K Lc (fun r => inlT K Lc (js r)) t).1 = 0 + ∑ r, t r • atLink (js r).1 (lieBasis N (js r).2) ∧
      (sliceJ K Lc (fun r => inlT K Lc (js r)) t).2 = 0 := by
  have e : ∀ r, eJ K Lc (inlT K Lc (js r)) = (EuclideanSpace.single (⟨(js r).1, hf r⟩, (js r).2) 1, 0) := fun r =>
    Prod.ext (dif_neg (hf r)) rfl
  rw [sliceJ_apply]
  refine ⟨?_, ?_⟩
  · rw [Prod.fst_sum, map_sum, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e r, Prod.smul_fst, map_smul, ext_single]
  · rw [Prod.snd_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [e r, Prod.smul_snd, smul_zero]

/-- A vertex with fine slots. -/
theorem phs_fine (H : HaarChart N) (O : LgOk N ρ) {y₀ : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)} {B₀ : Field (Torus Lc) (Lie N)}
    (hy : ∀ e, ‖extL K.b (K.fineSide Lc) y₀ e‖ < ρ) (hB : ∀ f, ‖B₀ f‖ < ρ) {d : ℕ} (hd : d ≤ 7)
    (hR : ∀ f : Link (Torus Lc), ContDiffAt ℝ d (RG K f.2) (0, bas K Lc y₀ B₀ f))
    {js : Fin d → FLabT (K.fineSide Lc) N} (hf : ∀ r, ¬ inTreeT K.b (js r).1) :
    iteratedFDeriv ℝ d (Phs K W0 y₀ B₀) 0 (fun r => eJ K Lc (inlT K Lc (js r))) =
      dirDeriv (fun B => torusPhi K W0 (expMul B (expField (extL K.b (K.fineSide Lc) y₀))) (expField B₀)) 0 (lk js) (bs js) := by
  have h := it_lin (sliceJ K Lc fun r => inlT K Lc (js r)) (Phs_sm (W0 := W0) hd H O hy hB hR) fun r => Pi.single r 1
  simp only [sliceJ_single] at h
  rw [← h]
  unfold dirDeriv
  congr 2
  funext t
  obtain ⟨e1, e2⟩ := sliceJ_fine hf t
  unfold Phs
  rw [e1, e2]
  congr 1
  funext f
  show expSU (0 : Lie N) * _ = _
  rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]

end One

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} {ρ : ℝ}

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (O : LgOk N ρ)
  (hcc : ∀ m, ∀ᶠ s : ℝ in 𝓝 0, extL K.b (K.fineSide (Lc m)) (cc m (s • A m)) = gam K UT A m s)

include h H O hcc

/-- **The vertices with fine slots.** -/
theorem VT_fine {d : ℕ} (hd : d ≤ 7) (m : ℕ) {js : Fin d → FLabT (fS K Lc m) N} (hf : ∀ r, ¬ inTreeT K.b (js r).1) :
    VT K W0 (cc m) (A m) (fun r => inlT K (Lc m) (js r)) = T3.mk fun n => taylorCoeff n fun s => vPhi K W0 UT A d m s js := by
  have e : VT K W0 (cc m) (A m) (fun r => inlT K (Lc m) (js r)) = tT fun s => vPhi K W0 UT A d m s js := by
    refine tT_congr ?_
    filter_upwards [base_ev H O (h.gam_smooth A m) (h.gam_zero H A m) (hcc m) d, hcc m] with s hs hs'
    rw [phs_fine H O hs.1 hs.2.1 hd hs.2.2.1 hf]
    unfold vPhi
    rw [← hs']
    rfl
  exact e

variable (hA : ∀ θ, 0 < θ → CLine h.hL θ A u)

include hA

theorem VT_fine_bd {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) : ∃ κ : ℝ, 0 < κ ∧ ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
    ∀ js : Fin d → FLabT (fS K Lc m) N, (∀ r, ¬ inTreeT K.b (js r).1) →
      n3 (VT K W0 (cc m) (A m) fun r => inlT K (Lc m) (js r)) ≤ C * Real.exp (θ * vpT js - κ * vlT js) := by
  obtain ⟨a, ha, hac⟩ := exists_rate h.c10
  have hc := W0.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set κ : ℝ := c / (4 * d)
  have hκ : 0 < κ := by positivity
  have hκd : κ * d = c / 4 := by simp only [κ]; field_simp
  refine ⟨κ / (4 * d), by positivity, fun θ hθ => ?_⟩
  set μ := min θ (min (κ / 8) (c / 4))
  have hμ : 0 < μ := lt_min hθ (lt_min (by positivity) (by positivity))
  have m1 : μ ≤ θ := min_le_left _ _
  have m2 : μ ≤ κ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : μ ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set θ' := min (μ / 8) (a / 2)
  have hθ' : 0 < θ' := lt_min (by positivity) (by positivity)
  have t1 : 8 * θ' ≤ μ := by have := min_le_left (μ / 8) (a / 2); linarith
  have t2 : 2 * θ' ≤ a := by have := min_le_right (μ / 8) (a / 2); linarith
  have g := h.phi_vertex H (hA θ' hθ') hθ' t2 hac hd0 t1 (by linarith : 4 * μ < κ) (by rw [hκd]; linarith)
  obtain ⟨D0, hD0, b0⟩ := g.vb 0 (by norm_num)
  obtain ⟨D1, hD1, b1⟩ := g.vb 1 (by norm_num)
  obtain ⟨D2, hD2, b2⟩ := g.vb 2 (by norm_num)
  refine ⟨3 * (D0 + D1 + D2), by positivity, ((b0.and b1).and b2).mono fun m hm js hf => ?_⟩
  rw [VT_fine h H O hcc hd m hf, mul_assoc]
  refine n3_mk_le fun n => ?_
  have hE : Real.exp (μ * vpT js) * Real.exp (-(κ / (4 * d) * vlT js)) ≤ Real.exp (θ * vpT js - κ / (4 * d) * vlT js) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e1 : μ * vpT js ≤ θ * vpT js := mul_le_mul_of_nonneg_right m1 (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _)
    rw [sub_eq_add_neg]
    exact add_le_add e1 le_rfl
  have q : ∀ {D v : ℝ}, 0 ≤ D → D ≤ D0 + D1 + D2 → |v| ≤ D * Real.exp (μ * vpT js) * Real.exp (-(κ / (4 * d) * vlT js)) →
      |v| ≤ (D0 + D1 + D2) * Real.exp (θ * vpT js - κ / (4 * d) * vlT js) := fun hD hD' hv => by
    rw [mul_assoc] at hv
    exact hv.trans (mul_le_mul hD' hE (by positivity) (hD.trans hD'))
  fin_cases n
  · exact q hD0 (by linarith) (hm.1.1 js)
  · exact q hD1 (by linarith) (hm.1.2 js)
  · exact q hD2 (by linarith) (hm.2 js)

omit O hcc in
/-- The limits of the vertices `vPhi`. -/
theorem vPhi_lim {d : ℕ} (hd0 : 0 < d) (js : Fin d → FLab N) {n : ℕ} (hn : n ≤ 2) :
    Tendsto (fun m => taylorCoeff n fun s => vPhi K W0 UT A d m s fun r => (fSys N h.hLf).pr m (js r)) atTop
      (𝓝 (phiZ K W0 (lnJ u) (ulim UZ u) n js)) := by
  obtain ⟨a, ha, hac⟩ := exists_rate h.c10
  have hc := W0.c_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨κ, hκ, hκd⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * d = c / 4 := ⟨c / (4 * d), by positivity, by field_simp⟩
  obtain ⟨μ, hμ, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ κ / 8 ∧ μ ≤ c / 4 :=
    ⟨min (κ / 8) (c / 4), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ', hθ', t1, t2⟩ : ∃ θ' : ℝ, 0 < θ' ∧ 8 * θ' ≤ μ ∧ 2 * θ' ≤ a :=
    ⟨min (μ / 8) (a / 2), lt_min (by positivity) (by positivity), by have := min_le_left (μ / 8) (a / 2); linarith,
      by have := min_le_right (μ / 8) (a / 2); linarith⟩
  exact (h.phi_vertex H (hA θ' hθ') hθ' t2 hac hd0 t1 (by linarith : 4 * μ < κ) (by rw [hκd]; linarith)).lim n hn js

theorem VT_fine_lim {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) {js : Fin d → FLab N} (hf : ∀ r, ¬ inTree K.b (js r).1) :
    Tendsto (fun m => VT K W0 (cc m) (A m) fun r => inlT K (Lc m) ((fSys N h.hLf).pr m (js r))) atTop
      (𝓝 (T3.mk fun n => phiZ K W0 (lnJ u) (ulim UZ u) n js)) := by
  have h1 := tends_mk (F := fun m n => taylorCoeff n fun s => vPhi K W0 UT A d m s fun r => (fSys N h.hLf).pr m (js r))
    (G := fun n => phiZ K W0 (lnJ u) (ulim UZ u) n js) fun n hn => vPhi_lim h H hA hd0 js hn
  have h2 : ∀ m, VT K W0 (cc m) (A m) (fun r => inlT K (Lc m) ((fSys N h.hLf).pr m (js r))) =
      T3.mk fun n => taylorCoeff n fun s => vPhi K W0 UT A d m s fun r => (fSys N h.hLf).pr m (js r) := fun m =>
    VT_fine h H O hcc hd m (js := fun r => (fSys N h.hLf).pr m (js r)) fun r ht => hf r ((tree_pr m _).1 ht)
  simp only [h2]
  exact h1

/-- **The vertices of `Φ` along a sequence of tori.** -/
theorem VT_VL {d : ℕ} (hd : d ≤ 7) (hd0 : 0 < d) {V' : (Fin d → JLab N) → T3}
    (h1 : ∀ is r₀ e α, is r₀ = (.inl e, α) → inTree K.b e → V' is = 0)
    (h2 : ∀ is, (∀ r e α, is r = (.inl e, α) → ¬ inTree K.b e) → ∀ r₀ f α, is r₀ = (.inr f, α) → V' is = mxZ K (lnJ u) (ulim UZ u) f is)
    (h3 : ∀ js : Fin d → FLab N, (∀ r, ¬ inTree K.b (js r).1) →
      V' (fun r => (.inl (js r).1, (js r).2)) = T3.mk fun n => phiZ K W0 (lnJ u) (ulim UZ u) n js) :
    VL (jSys K h.hL) (fun m is => VT K W0 (cc m) (A m) is) V' where
  bd := by
    obtain ⟨κ, hκ, hfine⟩ := VT_fine_bd h H O hcc hA hd hd0
    refine ⟨min κ 1, lt_min hκ one_pos, fun θ hθ => ?_⟩
    obtain ⟨C, hC, b⟩ := hfine θ hθ
    obtain ⟨C', hC', b'⟩ := mix_bd (W0 := W0) (cc := cc) h hA H O hcc hd hθ
    refine ⟨C + C', add_nonneg hC hC', (b.and b').mono fun m hm is => ?_⟩
    have hn := ndS_nonneg (S := jSys K h.hL) m is
    have g : ∀ {D k : ℝ}, 0 ≤ D → D ≤ C + C' → min κ 1 ≤ k → D * Real.exp (θ * npS (jSys K h.hL) m is - k * ndS (jSys K h.hL) m is) ≤
        (C + C') * Real.exp (θ * npS (jSys K h.hL) m is - min κ 1 * ndS (jSys K h.hL) m is) := fun hD hD' hk =>
      mul_le_mul hD' (Real.exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_right hk hn) _)) (Real.exp_pos _).le (hD.trans hD')
    by_cases ht : ∃ r e α, is r = (.inl e, α) ∧ inTreeT K.b e
    · obtain ⟨r, e, α, hr, he⟩ := ht
      rw [VT_tree is r e α he hr, n3_zero]; positivity
    push Not at ht
    by_cases hf : ∃ r f α, is r = (.inr f, α)
    · obtain ⟨r, f, α, hr⟩ := hf
      exact (hm.2 is r f α hr).trans (g hC' (by linarith) (min_le_right _ _))
    push Not at hf
    have hj : ∀ r, ∃ j : FLabT (fS K Lc m) N, is r = inlT K (Lc m) j := fun r => by
      rcases hi : is r with ⟨e | f, α⟩
      · exact ⟨(e, α), rfl⟩
      · exact absurd hi (hf r f α)
    choose js hjs using hj
    obtain rfl : is = fun r => inlT K (Lc m) (js r) := funext hjs
    exact (hm.1 js fun r => ht r _ _ rfl).trans (g hC (by linarith) (min_le_left _ _))
  lim is := by
    by_cases ht : ∃ r e α, is r = (.inl e, α) ∧ inTree K.b e
    · obtain ⟨r, e, α, hr, he⟩ := ht
      rw [h1 is r e α hr he]
      refine tendsto_const_nhds.congr fun m => ?_
      exact (VT_tree _ r (projLink (fS K Lc m) e) α ((tree_pr m e).2 he) (by rw [hr]; rfl)).symm
    push Not at ht
    by_cases hf : ∃ r f α, is r = (.inr f, α)
    · obtain ⟨r, f, α, hr⟩ := hf
      rw [h2 is ht r f α hr]
      exact mix_lim h hA H O hcc hd is r f α hr
    push Not at hf
    have hj : ∀ r, ∃ j : FLab N, is r = (.inl j.1, j.2) := fun r => by
      rcases hi : is r with ⟨e | f, α⟩
      · exact ⟨(e, α), rfl⟩
      · exact absurd hi (hf r f α)
    choose js hjs using hj
    obtain rfl : is = fun r => (.inl (js r).1, (js r).2) := funext hjs
    have hjt : ∀ r, ¬ inTree K.b (js r).1 := fun r => ht r _ _ rfl
    rw [h3 js hjt]
    exact VT_fine_lim h H O hcc hA hd hd0 hjt

end YMFlow.M3.Proofs.Retained
