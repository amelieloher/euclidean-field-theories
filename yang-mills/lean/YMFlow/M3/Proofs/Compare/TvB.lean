module

public import YMFlow.M3.Proofs.Compare.Fac
public import YMFlow.M3.Proofs.Compare.CellZ
public import YMFlow.M3.Proofs.Compare.GLead

/-!
# l.compare: part (ii) of l.twovertices for the linear part of the weight (Step 4)

The graph of `Φ'''`, `Φ'''` with the lines `Σ_{x,y}(e - x)_i 𝒟(e,x)𝓘₀(x,y)∂_iχ_R(y - z)ℳ_c(y,z)`, `𝒢`, `𝒢` is `O(R⁻¹(1 + log R)^C)`: the lines are
leads up to a factor `R⁻¹`, and the first vertex has the cancellation (c) (`cell_W7`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open scoped ContDiff

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) {X : Lie N} {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  {χ : ℝ → ℝ}

theorem thC_w7 (b : ℕ) (i : Dir) (c : Fin (4 + 3) → JSlot N) (d : Fin (0 + 3) → JSlot N) : w7 (thC b i) c d = pI b i c := rfl

theorem pI_bd {b : ℕ} (i : Dir) (c : Fin (4 + 3) → JSlot N) : |pI b i c| ≤ (1 + cfgDist b c) ^ (6 : ℝ) := by
  have h0 := cfgDist_nonneg (b := b) c
  have h1 := YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c 3
  have h2 := YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c 5
  have h3 := YMFlow.Lib.Misc.abs_le_enorm4 ((jointSiteSites b).pos (c 3).1 - ptR (sCellPt b (c 0).1)) i
  have h4 := YMFlow.Lib.Misc.abs_le_enorm4 ((jointSiteSites b).pos (c 5).1 - ptR (sCellPt b (c 0).1)) i
  have h5 := abs_sub (((jointSiteSites b).pos (c 3).1 - ptR (sCellPt b (c 0).1)) i) (((jointSiteSites b).pos (c 5).1 - ptR (sCellPt b (c 0).1)) i)
  have e : ((jointSiteSites b).pos (c 3).1 - ptR (sCellPt b (c 0).1)) i - ((jointSiteSites b).pos (c 5).1 - ptR (sCellPt b (c 0).1)) i =
      (jointSiteSites b).pos (c 3).1 i - (jointSiteSites b).pos (c 5).1 i := by simp only [Pi.sub_apply]; ring
  rw [e] at h5
  have h6 : (1 + cfgDist b c) ^ (2 : ℝ) ≤ (1 + cfgDist b c) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at h6
  unfold pI
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (dl_abs c)).trans ?_
  nlinarith

section Main

variable {Mc : ℝ → TKer N (Pt ℤ) JLink} {Fn : FnT N} {C : ℝ} {Cq A : ℕ → ℝ} {G : ℝ → TKer N JLink JLink}

theorem hs_mcI (h : McOk K.b X Mc Fn C Cq A) (hχ : IsCutoff χ) (i : Dir) :
    TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (mcL K.b X Mc Fn (gI χ i)) fun R => R⁻¹ * R ^ (-3 : ℝ) := by
  obtain ⟨B, hB, hg⟩ := gI_bd hχ i
  obtain ⟨B₀, hB₀, hg'⟩ := gI_bdd hχ
  exact hs_mcL (YMFlow.Lib.Misc.K_b_pos K) h (fun R hR => inv_nonneg.2 (by linarith)) (fun R _ => gI_contDiff hχ i R) hB hg hB₀ (hg' i)

theorem kg_mcI (h : McOk K.b X Mc Fn C Cq A) (hχ : IsCutoff χ) (i : Dir) {R : ℝ} (hR : 2 ≤ R) :
    KG (jointSiteSites K.b) (jointSiteSites K.b) (fun _ : Unit => 1) fun _ => mcL K.b X Mc Fn (gI χ i) R :=
  kg_at (kr_of_hasSize (hs_mcI K h hχ i) ⟨1, -4, zero_le_one, fun R hR => by
    rw [one_mul, ← Real.rpow_neg_one R, ← Real.rpow_add (by linarith)]; norm_num⟩) hR

/-- The support: the line vanishes outside the annulus. -/
theorem supp_mcI (hχ : IsCutoff χ) (i : Dir) {R : ℝ} (hR : 2 ≤ R) {V : (Fin (4 + 3) → JSlot N) → T3} {V' : (Fin (0 + 3) → JSlot N) → T3}
    {w : (Fin (4 + 3) → JSlot N) → (Fin (0 + 3) → JSlot N) → ℝ} {L₀ L₂ : TKer N JSite JSite} {n : Fin 3} {c : Fin (4 + 3) → JSlot N} {d : Fin (0 + 3) → JSlot N}
    (h : twoVertexSummand K.b (fun c j => V c j) (fun c j => V' c j) ![L₀, mcL K.b X Mc Fn (gI χ i) R, L₂] w n (c, d) ≠ 0) :
    R - 6 * (1 + max (cfgDist K.b c) (cfgDist K.b d)) ≤ enorm4 (cdx K.b c d) ∧
      enorm4 (cdx K.b c d) ≤ 2 * R + 6 * (1 + max (cfgDist K.b c) (cfgDist K.b d)) := by
  have h1 : gI χ i R ((jointSiteSites K.b).pos (c 1).1 - (jointSiteSites K.b).pos (d 1).1) ≠ 0 := fun h0 => h (by
    rw [tvs_at]; unfold Fg
    rw [mcL_fac (gI χ i) R (c 1) (d 1), h0, zero_smul, mul_zero, zero_mul, mul_zero, smul_zero, ite_self]; rfl)
  obtain ⟨h2, h3⟩ := gI_supp hχ (by linarith) h1
  have h4 := near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge (b := K.b) c 1) (YMFlow.Lib.LatticeSym.cfgDist_ge (b := K.b) d 1)
  have h5 := (cfgDist_nonneg (b := K.b) c).trans (le_max_left _ (cfgDist K.b d))
  set y := (jointSiteSites K.b).pos (c 1).1 - (jointSiteSites K.b).pos (d 1).1
  have t2 := YMFlow.Lib.Misc.enorm4_le_add y (cdx K.b c d)
  have t3 := YMFlow.Lib.Misc.enorm4_le_add (cdx K.b c d) y
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm (cdx K.b c d) y] at t3
  constructor <;> linarith

/-- **Part (ii) of l.twovertices for one component.** -/
theorem tvB_i (hTV : TwoVertices.Stmt N) (hX : ‖X‖ = 1) (h : McOk K.b X Mc Fn C Cq A) (hχ : IsCutoff χ)
    (hG : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R)) fun R => R ^ (-2 : ℝ))
    (hG' : TKer.HasSize X (jointSiteSites K.b) (jointSiteSites K.b) (sType K.b) (sType K.b) (fun R => sG (G R) - lineLead K.b X (gL K.b X) R)
      fun R => R ^ (-2 : ℝ) * R⁻¹)
    (i : Dir) :
    (∀ R, 2 ≤ R → SmC K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2)
      (kap (thC K.b i) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (gI χ i) R)) (sG (G R)) (sG (G R)))) ∧
    ∃ C' : ℝ, ∀ R : ℝ, 2 ≤ R → |CG K.b (.inl 1) w1 (T2 (vP K X W0 2) (vP K X W0 2)
      (kap (thC K.b i) (vD K.b X 0) (i0K K X) (mcL K.b X Mc Fn (gI χ i) R)) (sG (G R)) (sG (G R))) 2| ≤ C' * R⁻¹ * (1 + Real.log R) ^ C' := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hS0 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R ^ (-2 : ℝ) := fun R hR => Real.rpow_nonneg (by linarith) _
  set V : (Fin (4 + 3) → JSlot N) → T3 := W7 (vP K X W0 2) (vD K.b X 0) (i0K K X) with hVd
  have hV : VOk X (jointSiteSites K.b) fun _ : Unit => V := vok_W7 hb (vok_vP K X W0 2) (vok_vD K X 0) (vok_i0K K X)
  let L : Fin 3 → ℝ → TKer N JSite JSite := ![fun R => sG (G R), mcL K.b X Mc Fn (gI χ i), fun R => sG (G R)]
  have eL : ∀ R, (fun a => L a R) = ![sG (G R), mcL K.b X Mc Fn (gI χ i) R, sG (G R)] := fun R => funext fun a => by fin_cases a <;> rfl
  obtain ⟨h1, h2, -, -, h4, -⟩ := hTV K.b hb X hX 4 0 (fun _ c j => V c j) (fun _ c j => sw (vP K X W0 2) c j)
    (VOk.isVertex_const hb hV) (VOk.isVertex_const hb (vok_sw (vok_vP K X W0 2))) L
    ![fun R => R ^ (-2 : ℝ), fun R => R⁻¹ * R ^ (-3 : ℝ), fun R => R ^ (-2 : ℝ)] (fun _ => 1) (fun _ => w7 (thC K.b i)) 6
    (fun _ _ => zero_le_one) (fun a => by fin_cases a; exacts [hG, hs_mcI K h hχ i, hG]) (fun R c d hR => by
      rw [thC_w7, one_mul]
      exact (pI_bd i c).trans (Real.rpow_le_rpow (by linarith [cfgDist_nonneg (b := K.b) c]) (by linarith [le_max_left (cfgDist K.b c) (cfgDist K.b d)])
        (by norm_num))) (fun R n c d hR h => by
      rw [eL] at h
      exact supp_mcI K hχ i hR h)
  have hcs := fun cv => h2 (fun _ => pI K.b i) (fun R c _ => pI_bd i c) 2 le_rfl cv
  obtain ⟨C', hC'⟩ := h4 (fun _ => pI K.b i) (fun _ _ _ => 1) ![gL K.b X, mcF K.b X Mc Fn (gI χ i), gL K.b X]
    (fun R c d => by rw [thC_w7, mul_one]) (fun R c _ => pI_bd i c) (fun R y c _ => by
      rw [abs_one, one_mul]
      exact Real.one_le_rpow (by linarith [cfgDist_nonneg (b := K.b) c]) (by norm_num))
    (fun a o τ α β => by
      obtain ⟨B, hB, hg⟩ := gI_bd hχ i
      fin_cases a
      · exact gL_hsf hb o τ α β
      · exact mcF_hsf hb h (fun R hR => inv_nonneg.2 (by linarith)) (fun R _ => gI_contDiff hχ i R) hB hg o τ α β
      · exact gL_hsf hb o τ α β)
    (fun a => by
      fin_cases a
      · exact hG'
      · exact hs_zero (fun R hR => mul_nonneg (mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg (by linarith) _)) (inv_nonneg.2 (by linarith)))
          fun R => sub_self _
      · exact hG')
    (fun R _ cv => cell_W7 K X W0 i cv (hcs cv))
  have hF : ∀ R, 2 ≤ R → Sm (Fg K.b V (sw (vP K X W0 2)) (w7 (thC K.b i)) (sG (G R)) (mcL K.b X Mc Fn (gI χ i) R) (sG (G R))) := fun R hR =>
    sm_Fg fun n => by have := h1 R hR n; rwa [eL R] at this
  have hE := fun R hR => ext7 (V := vP K X W0 2) (V' := vP K X W0 2) (hF R hR) fun e z =>
    sm_kap hb (vok_vD K X 0) (vok_i0K K X) (kg_mcI K h hχ i hR) (thC_bdd i) e z
  refine ⟨fun R hR => (hE R hR).1, C', fun R hR => ?_⟩
  rw [(hE R hR).2, ← tvs_sum (hF R hR), ← eL R]
  refine (hC' R hR).trans (le_of_eq ?_)
  have hR0 : 0 < R := by linarith
  have e1 : R ^ (-2 : ℝ) * (R⁻¹ * R ^ (-3 : ℝ)) * R ^ (-2 : ℝ) * R ^ 8 = 1 := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_natCast R 8, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    norm_num
  show C' * R⁻¹ * 1 * R ^ (-2 : ℝ) * (R⁻¹ * R ^ (-3 : ℝ)) * R ^ (-2 : ℝ) * R ^ 8 * (1 + Real.log R) ^ C' = _
  calc _ = C' * R⁻¹ * (R ^ (-2 : ℝ) * (R⁻¹ * R ^ (-3 : ℝ)) * R ^ (-2 : ℝ) * R ^ 8) * (1 + Real.log R) ^ C' := by ring
    _ = _ := by rw [e1, mul_one]

end Main

end YMFlow.M3.Proofs.Compare
