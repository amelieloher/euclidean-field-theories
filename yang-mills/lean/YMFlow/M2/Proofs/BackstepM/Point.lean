module

public import YMFlow.M2.Proofs.BackstepM.OnU

/-!
# BackstepM, helper: the pointwise estimate on `𝒰`

For `V ∈ 𝒰` the difference of the lemma is at most `M · P̃_V(bad) + Σ_k |error of Step 3| + b`, with `b` the error of
Step 2 and the terms of order `> n`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The polynomial bound of the variables (12:184). -/
theorem eval_Bfield_le {L : ℕ+} {c₁ : ℝ} (hc : LogRadius N c₁) {X₀ : Lie N} (hX : ‖X₀‖ = 1) {Q : ZPoly N} {D : ℕ}
    (hd : Q.DegLE D) (hS : Q.IsSymm) {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (hQ : ZPoly.wnorm ν Q ≤ ENNReal.ofReal C) (β : ℝ) (R : ℕ) (U : Field (Torus L) (SU N)) :
    |Q.eval (Bfield β c₁ X₀ R U)| ≤ C * (1 + 2 * Real.sqrt β) ^ D :=
  zeval_le hd hS hν hC hQ fun e => YMFlow.Lib.Haar.norm_Bfield_le hc hX R U e

section

variable {F : Flow K} {m' : ℕ} {hm1 : F.Def (m' + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}

/-- `⟨Σ_k s^k f̃_k⟩ = Σ_k s^k ⟨f̃_k⟩`. -/
theorem avg_sum_zres (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m' hm1 c₁ χ₀ 10) (n : ℕ)
    (X : Finset (Link ℤ)) {f : ℕ → ZPoly N} {D : ℕ → ℕ} (hd : ∀ k, (f k).DegLE (D k)) (s : ℝ)
    (V : Field (Torus (F.side (m' + 1))) (SU N)) :
    S.avg (fun A _ => ∑ k ∈ Finset.range (n + 1), s ^ k * (zres X (f k)).eval (periodic (F.side m') A)) V =
      ∑ k ∈ Finset.range (n + 1), s ^ k * S.avg (fun A _ => (zres X (f k)).eval (periodic (F.side m') A)) V := by
  rw [avg_sum _ _ _ fun k _ => avgIntegrable_const_mul _ _ _ (avgIntegrable_zres hc hχ S X (hd k) V)]
  exact Finset.sum_congr rfl fun k _ => avg_const_mul _ _ _ _

/-- A bound of the cut-off sum, for fixed data. -/
theorem exists_bound_sum_zres (hc : LogRadius N c₁) (S : EventSetting F m' hm1 c₁ χ₀ 10) (n : ℕ)
    (X : Finset (Link ℤ)) {f : ℕ → ZPoly N} {D : ℕ → ℕ} (hg : ∀ k, Good (f k) (D k)) (s : ℝ) :
    ∃ Mg : ℝ, ∀ U V, |∑ k ∈ Finset.range (n + 1),
      s ^ k * (zres X (f k)).eval (periodic (F.side m') (S.Afld U V))| ≤ Mg := by
  have h : ∀ k, ∃ Mk : ℝ, ∀ U V, |s ^ k * (zres X (f k)).eval (periodic (F.side m') (S.Afld U V))| ≤ Mk := by
    intro k
    obtain ⟨hd, hS, ν, hν, hn⟩ := hg k
    have hz : ZPoly.wnorm ν (zres X (f k)) ≠ ⊤ := ne_top_of_le_ne_top hn (wnorm_zres_le X _ ν)
    refine ⟨|s ^ k| * ((ZPoly.wnorm ν (zres X (f k))).toReal * (1 + 2 * |S.s⁻¹|) ^ D k), fun U V => ?_⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact zeval_le (zres_degLE X hd) (zres_symm X hS) hν.le ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hz).ge fun e => norm_Afld_le hc S _ _ _
  choose Mk hMk using h
  exact ⟨∑ k ∈ Finset.range (n + 1), Mk k, fun U V =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hMk k U V)⟩

/-- The value of `𝒮_{m'}[s,ϱ]P` at `B_{m'+1}` on `𝒰`: `ϱB_{m'+1} = B` there (12:151). -/
theorem stepMap_on (hTP : TreePolyN.Stmt N) (hA : FormalZ.PartAlg K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)
    {m : ℕ} {X₀ : Lie N} {cB : ℝ} {S : EventSetting F m' hm1 c₁ χ₀ 10} (hG : IsGood F m X₀ cB S) {ν : ℝ}
    (hν : 0 < ν) {d : ℕ} {P : ZPoly N} (hd : P.DegLE d) (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≠ ⊤) (s : ℝ)
    {V : Field (Torus (F.side (m' + 1))) (SU N)} (hV : V ∈ S.𝒰) :
    (stepMap K H n Fd.W m' s (Real.sqrt (F.βs m' / F.βs (m' + 1))) P).eval
        (Bfield (F.βs (m' + 1)) c₁ X₀ S.RY V) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k), s ^ (k + j) *
        (avgLevel K H n Fd.W m' (compWPoly P k) j).eval (boxField S.RY (S.Bfld V)) := by
  rw [hG.box_eq V hV]
  refine stepMap_eval H n Fd.W m' s _ P (D := d + n) (fun k j hkj l hl => ?_)
    (stepMap_degLE hTP hA H n Fd.W m' s _ hν hd hS hP) (boxLinks S.RY ×ˢ Finset.univ) _ fun x hx => ?_
  · exact (hA _ _ n Fd.W H m' _ (d + k) j).1 (compWPoly_degLE hTP hν k hd hS hP) l (by omega)
  · have hx' : ¬ InBox S.RY x.1 := fun h =>
      hx (Finset.mem_product.2 ⟨mem_boxLinks.2 h, Finset.mem_univ _⟩)
    rw [YMFlow.Lib.Taylor.coord, Bfield_of_not_box _ _ _ _ hx', inner_zero_right]

end

/-- **The pointwise estimate on `𝒰`.** -/
theorem diffV_le (hTP : TreePolyN.Stmt N) (hA : FormalZ.PartAlg K) (hCL : CondLaw.PartA N ε K)
    (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) {F : Flow K} {m m' : ℕ} {hm1 : F.Def (m' + 1)} {c₁ : ℝ}
    {χ₀ : ℝ → ℝ} (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) {X₀ : Lie N} (hX : ‖X₀‖ = 1) {cB : ℝ}
    {S : EventSetting F m' hm1 c₁ χ₀ 10} (hG : IsGood F m X₀ cB S) (hL : 0 < Real.log (F.βs m'))
    (hs0 : 0 ≤ S.s) (hs1 : S.s ≤ 1) {ν : ℝ} (hν : 0 < ν) {d : ℕ} {P : ZPoly N} (hd : P.DegLE d) (hS : P.IsSymm)
    (hP : ZPoly.wnorm ν P ≤ 1) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (h2 : ∀ U V, S.chi U V ≠ 0 →
      |P.eval (Bfield (F.βs m') c₁ X₀ S.RY U) - ∑ k ∈ Finset.range (n + 1), S.s ^ k *
        (zres (freeHat K.b S.RY) (compWPoly P k)).eval (periodic (F.side m') (S.Afld U V))| ≤ b)
    {V : Field (Torus (F.side (m' + 1))) (SU N)} (hV : V ∈ S.𝒰)
    (hTV : ∀ k ≤ n, ∀ j ≤ n,
      |(avgLevel K H n Fd.W m' (compWPoly P k) j).eval (boxField S.RY (S.Bfld V))| ≤ T) :
    |diffV H Fd F m' hm1 c₁ X₀ S.RY P V| ≤
      |(1 + 2 * Real.sqrt (F.βs m')) ^ d * badP S V +
        (∑ k ∈ Finset.range (n + 1), |err3 H Fd S (compWPoly P k) V|)| +
      (b + S.s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * T)) := by
  have hP' : ZPoly.wnorm ν P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hgood : ∀ k, Good (compWPoly P k) (d + k) := good_compWPoly (tpf hTP) ⟨hd, hS, ν, hν, hP'⟩
  obtain ⟨Mg, hMg⟩ := exists_bound_sum_zres hc S n (freeHat K.b S.RY) hgood S.s
  have hM : ∀ U : Field (Torus (F.side m')) (SU N), |P.eval (Bfield (F.βs m') c₁ X₀ S.RY U)| ≤
      (1 + 2 * Real.sqrt (F.βs m')) ^ d := fun U =>
    (eval_Bfield_le hc hX hd hS hν.le zero_le_one (hP.trans (by simp)) _ _ U).trans (by rw [one_mul])
  have t1 := replace_le hCL hc hχ S hL (measurable_eval_Bfield hc (F.βs m') X₀ S.RY hd) (by positivity) hb hM
    (g := fun A => ∑ k ∈ Finset.range (n + 1), S.s ^ k *
      (zres (freeHat K.b S.RY) (compWPoly P k)).eval (periodic (F.side m') A))
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_zres_periodic _ (hgood k).1 _)) hMg h2 hV
  rw [avg_sum_zres hc hχ S n _ (fun k => (hgood k).1)] at t1
  have e1 : diffV H Fd F m' hm1 c₁ X₀ S.RY P V =
      (∫ q, P.eval (Bfield (F.βs m') c₁ X₀ S.RY q.1) ∂(F.condLaw m' hm1 V)) -
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k), S.s ^ (k + j) *
          (avgLevel K H n Fd.W m' (compWPoly P k) j).eval (boxField S.RY (S.Bfld V)) := by
    unfold diffV
    congr 1
    exact stepMap_on hTP hA H Fd hG hν hd hS hP' S.s hV
  rw [e1, sum_split n S.s (fun k => S.avg (fun A _ =>
    (zres (freeHat K.b S.RY) (compWPoly P k)).eval (periodic (F.side m') A)) V)]
  have t3 := rest_le hs0 hs1 hT hTV
  have t2 : |∑ k ∈ Finset.range (n + 1), S.s ^ k * err3 H Fd S (compWPoly P k) V| ≤
      ∑ k ∈ Finset.range (n + 1), |err3 H Fd S (compWPoly P k) V| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1)
  unfold err3 at t2 ⊢
  refine (_root_.abs_add_le _ _).trans ((add_le_add ((_root_.abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  refine le_trans (le_of_eq ?_) (add_le_add (le_abs_self _) le_rfl)
  ring

end YMFlow.M2.Proofs.BackstepM
